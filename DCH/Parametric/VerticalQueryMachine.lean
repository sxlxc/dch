module

public import DCH.Queries.Machine.VerticalFold
public import DCH.Parametric.QueryProjection
public import DCH.Machine.GrowingFields
import Mathlib.Tactic

/-! A physical arbitrary-time directional query, given the resident
secondary routines on a common heap. The collector and the secondary fold
share the same homogeneous probe and release the entire search path. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.VerticalQueryMachine

open PointerMachine IntervalTree Merger.Physical.BridgeCode Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic.RecordKeys (Root)
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

abbrev Local := VerticalFold.Local
abbrev Mem := VerticalFold.Mem
abbrev Code := VerticalFold.Code

/-- At entry register zero is the resident root, or null for the empty
tree. Registers one and two hold the query numerator and denominator. -/
def setup : Code := ops [.assignment (.copy 1 8), .assignment (.copy 2 9),
  .assignment (.clear 3), .assignment (.clear 6), .assignment (.clear 7)]

def beginFold : Code := .seq (ops [.assignment (.copy 6 11), .assignment (.copy 8 6),
  .assignment (.copy 9 7), .assignment (.clear 3), .assignment (.clear 14)]) VerticalFold.testHead

def reply : Code := ops [.assignment (.copy 3 0),.assignment (.copy 4 1),.assignment (.copy 5 2)]

def firstPhase : Routine 15 4 :=
  .seq 0 (setup.code 0) (.seq 0 (rootProgram.bank 7) (beginFold.code 0))

def lastPhase (Q : Routine (15+K) 4) : Routine (15+K) 4 :=
  .seq (Fin.castAdd K 0) (VerticalFold.loop Q) ((reply.code 0).bank K)

def program (Q : Routine (15+K) 4) : Routine (15+K) 4 :=
  .seq (Fin.castAdd K 0) (firstPhase.bank K) (lastPhase Q)

abbrev Phases (Q : Routine (15+K) 4) := RecordFields.Phases (firstPhase.bank K) (lastPhase Q)

abbrev low (s : Local) : IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine.Mem := s.base (R:=8) (K:=7)

def RootAt (address : ℕ → ℕ) (s : Local) (rt : Root) := RootRep address (low s) rt

private theorem setup_runs (s : Local) (address : ℕ → ℕ) (rt : Root) (q : Ratio)
    (rep : RootAt address s rt) (n : s.reg 1 = .scalar q.num) (d : s.reg 2 = .scalar q.den) :
    ∃ z, (setup.code 0).Runs s z 10 s.size ∧ z.heap = s.heap ∧ RootRep address (low z) rt ∧
      IntervalTree.BTree.Addressed.DirectoryMachine.Probe (some q) (base (low z)).reg ∧
      (low z).reg 6 = .nil ∧ (low z).reg 7 = .nil ∧ z.reg 8 = .scalar q.num ∧ z.reg 9 = .scalar q.den := by
  let z := ((((s.put 8 (s.reg 1)).put 9 (s.reg 2)).put 3 .nil).put 6 .nil).put 7 .nil
  have run : setup.exec s = some z := by simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,z,Store.put,Function.update]
  refine ⟨z,(setup.sound 0 run).1,rfl,?_,⟨rfl,n,d⟩,rfl,rfl,n,d⟩
  cases rt with
  | empty => exact rep
  | live _ _ => exact rep

private theorem begin_runs (s : Local) (q : Ratio) (n : s.reg 8 = .scalar q.num)
    (d : s.reg 9 = .scalar q.den) :
    ∃ z, (beginFold.code 0).Runs s z 13 s.size ∧ z.heap = s.heap ∧
      VerticalFold.Ready z q.num q.den (s.reg 6) none := by
  let t := ((((s.put 11 (s.reg 6)).put 6 (s.reg 8)).put 7 (s.reg 9)).put 3 .nil).put 14 .nil
  let u := t.put 13 (VerticalFold.flag (s.reg 6))
  have exec : beginFold.exec s = some u := by
    by_cases e : s.reg 6 = .nil <;>
      simp [beginFold,ops,VerticalFold.testHead,VerticalFold.flag,assign,Script.exec,Atom.exec,Assignment.eval,
        Comparison.target,u,t,Store.put,Function.update,e]
  exact ⟨u,(beginFold.sound 0 exec).1,rfl,⟨n,d⟩,rfl,rfl,rfl,rfl⟩

private theorem first_runs (s : Local) (address : ℕ → ℕ) (rt : Root) (q : Ratio)
    (rep : RootAt address s rt) (n : s.reg 1 = .scalar q.num) (d : s.reg 2 = .scalar q.den)
    (look : ℕ → TimeM ℕ (Option Point)) :
    let ids := ((rootPath q.value rt).map address).reverse
    ∃ u w, firstPhase.Runs s u (26+28*(rt.descend look (directedLower q.value) q.value).time)
        (s.size+ids.length) ∧ OwnedStack s.heap u.heap w ids ∧
      VerticalFold.Ready u q.num q.den w none ∧ u.size = s.size+ids.length := by
  obtain ⟨z,start,zh,stored,probe,empty,flag,nz,dz⟩ := setup_runs s address rt q rep n d
  obtain ⟨m,call,size,stack,_⟩ := root_runs address q rt (low z) stored probe empty flag look (directedLower q.value)
  let u := m.extend (z.extra (R:=8) (K:=7))
  have go := rootProgram.bank_runs (z.extra (R:=8) (K:=7)) call
  rw [Store.extend_base] at go
  have reg (i : Fin 7) : u.reg (Fin.natAdd 8 i) = z.reg (Fin.natAdd 8 i) := by
    simp only [u, Store.extend, Fin.addCases_right, Store.extra]
  have head : u.reg 6 = m.reg 6 := by
    change Fin.addCases (motive:=fun _ => Word) m.reg (z.extra (R:=8) (K:=7)) (Fin.castAdd 7 (6 : Fin 8)) = _
    rw [Fin.addCases_left]
  obtain ⟨v,finish,vh,rdy⟩ := begin_runs u q ((reg 0).trans nz) ((reg 1).trans dz)
  have allRuns := Routine.seq_runs 0 start (Routine.seq_runs 0 go finish)
  have zs : (low z).size = s.size := congrArg (fun h => h.keys.card) zh
  have us : u.size = m.size := rfl
  have vs : v.size = m.size := congrArg (fun h => h.keys.card) vh
  refine ⟨v,m.reg 6,allRuns.mono (by omega) ?_,?_,head ▸ rdy,?_⟩
  · simp only [List.length_reverse,List.length_map]
    rw [us,zs,size,zs]
    omega
  · rw [vh,←zh]
    exact stack
  · simp only [List.length_reverse,List.length_map]
    omega

private theorem reply_runs (s : Local) {q : Option Point} (answer : VerticalMerge.Candidate (VerticalFold.mergeMem s) q) :
    ∃ u, (reply.code 0).Runs s u 6 s.size ∧ u.heap=s.heap ∧ PointReply (K:=2) (VerticalFold.mergeMem u) q := by
  let u := ((s.put 0 (s.reg 3)).put 1 (s.reg 4)).put 2 (s.reg 5)
  have ev : reply.exec s = some u := by simp [reply,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put,Function.update]
  refine ⟨u,(reply.sound 0 ev).1,rfl,?_⟩
  cases q with
  | none => exact answer
  | some p => exact ⟨answer.1,answer.2.1,answer.2.2⟩

private theorem unique {S x} {a b : Option Point} (ha : DirectionalAnswer S x a)
    (hb : DirectionalAnswer S x b) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some q => exact (Finset.notMem_empty q ((show S=∅ from ha) ▸ hb.1)).elim
  | some p =>
    cases b with
    | none => exact (Finset.notMem_empty p ((show S=∅ from hb) ▸ ha.1)).elim
    | some q => exact congrArg some (Kinetic.RightActive.unique ha.1 hb.1 ha.2 hb.2)

private theorem fold_valid (address : ℕ → ℕ) (resident : ℕ → Finset Point) (x : ℝ)
    (look : ℕ → TimeM ℕ (Option Point)) (ns : List ℕ)
    (valid : ∀ i∈ns, DirectionalAnswer (resident (address i)) x (look i).ret) :
    DirectionalAnswer (VerticalFold.covering resident (ns.map address).reverse ∅) x
      (ns.foldr (fun i a => directedLower x (look i).ret a) none) := by
  simp only [VerticalFold.covering,List.foldl_reverse,List.foldr_map]
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    exact directedLower_valid (valid i List.mem_cons_self) (ih (fun k hk => valid k (List.mem_cons_of_mem _ hk)))

private theorem path_answer (rt : Root) (look : ℕ → TimeM ℕ (Option Point)) (x : ℝ) :
    (rt.descend look (directedLower x) x).ret =
      (rootPath x rt).foldr (fun i a => directedLower x (look i).ret a) none := by
  cases rt with
  | empty => rfl
  | live h t => exact descend_path ..

/-- The output equals the functional hierarchy's directional answer. The
secondary contract is needed only at resident handles on this search path. -/
theorem query_phases {K : ℕ} (Q : Routine (15+K) 4) (s : Mem K) (address : ℕ → ℕ)
    (rt : Root) (q : Ratio) (look : ℕ → TimeM ℕ (Option Point)) (resident : ℕ → Finset Point)
    (time : ℕ → ℕ) (space : ℕ)
    (sec : VerticalFold.Secondary Q (fun i => i ∈ (rootPath q.value rt).map address) resident s.heap time space)
    (rep : RootAt address s.base rt) (n : s.base.reg 1 = .scalar q.num) (d : s.base.reg 2 = .scalar q.den)
    (valid : ∀ i ∈ rootPath q.value rt, DirectionalAnswer (resident (address i)) q.value (look i).ret) :
    let ref := rt.descend look (directedLower q.value) q.value
    let ids := ((rootPath q.value rt).map address).reverse
    ∃ u, Phases Q s u (35 + 28*ref.time + VerticalFold.work time ids) (s.size+ids.length+space) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ref.ret ∧ u.heap=s.heap := by
  obtain ⟨u,w,run,stack,ready,size⟩ := first_runs s.base address rt q rep n d look
  have first := firstPhase.bank_runs s.extra run
  rw [Store.extend_base] at first
  let z : Mem K := u.extend s.extra
  have zr : z.base=u := Store.base_extend ..
  have allowed (i) (hi : i ∈ ((rootPath q.value rt).map address).reverse) :
      i ∈ (rootPath q.value rt).map address := List.mem_reverse.mp hi
  have init : DirectionalAnswer ∅ (q.num/q.den) none := rfl
  obtain ⟨t,ans,fold,done_,good,restore⟩ :=
    VerticalFold.loop_runs (s:=z) sec stack allowed q.positive (zr ▸ ready) init
  have ansEq := unique good (fold_valid address resident q.value look (rootPath q.value rt) valid)
  rw [←path_answer rt look q.value] at ansEq
  obtain ⟨v,ret,vh,result⟩ := reply_runs t.base done_.2.1
  have last := (reply.code 0).bank_runs t.extra ret
  rw [Store.extend_base] at last
  let fin := v.extend t.extra
  have finReg : fin.base = v := Store.base_extend ..
  have all_ := RecordFields.phases_seq first (Routine.seq_runs (Fin.castAdd K 0) fold last)
  have ts : t.base.size = s.size := congrArg (fun h => h.keys.card) restore
  have zs : z.size = s.base.size + ((rootPath q.value rt).map address).reverse.length := size
  refine ⟨fin,all_.mono (by omega) ?_,?_,vh.trans restore⟩
  · rw [zs,ts]
    change max (s.size+_) (max (s.size+_+space) s.size) ≤ _
    omega
  · rw [finReg,←ansEq]
    exact result

theorem query {K : ℕ} (Q : Routine (15+K) 4) (s : Mem K) (address : ℕ → ℕ)
    (rt : Root) (q : Ratio) (look : ℕ → TimeM ℕ (Option Point)) (resident : ℕ → Finset Point)
    (time : ℕ → ℕ) (space : ℕ)
    (sec : VerticalFold.Secondary Q (fun i => i ∈ (rootPath q.value rt).map address) resident s.heap time space)
    (rep : RootAt address s.base rt) (n : s.base.reg 1 = .scalar q.num) (d : s.base.reg 2 = .scalar q.den)
    (valid : ∀ i ∈ rootPath q.value rt, DirectionalAnswer (resident (address i)) q.value (look i).ret) :
    let ref := rt.descend look (directedLower q.value) q.value
    let ids := ((rootPath q.value rt).map address).reverse
    ∃ u, (program Q).Runs s u (35 + 28*ref.time + VerticalFold.work time ids) (s.size+ids.length+space) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ref.ret ∧ u.heap=s.heap := by
  obtain ⟨u,phases,rest⟩ := query_phases Q s address rt q look resident time space sec rep n d valid
  exact ⟨u,phases.runs _,rest⟩

private theorem work_bound (ns : List ℕ) (address time clock : ℕ → ℕ) (C : ℕ)
    (bounded : ∀ i∈ns, time (address i) ≤ C*(clock i+1)) :
    VerticalFold.work time (ns.map address).reverse ≤
      (C+51)*((ns.map clock).sum+ns.length) := by
  simp only [VerticalFold.work,List.map_reverse,List.sum_reverse_nat,List.map_map,Function.comp_def]
  induction ns with
  | nil => simp
  | cons i ns ih =>
    have tail := ih (fun j hj => bounded j (List.mem_cons_of_mem i hj))
    have next := bounded i List.mem_cons_self
    have per : time (address i) + 51 ≤ (C+51)*(clock i+1) := by
      nlinarith [Nat.zero_le (clock i)]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    calc
      _ ≤ (C+51)*(clock i+1)+(C+51)*((ns.map clock).sum+ns.length) := Nat.add_le_add per tail
      _ = _ := by ring

theorem budget (rt : Root) (look : ℕ → TimeM ℕ (Option Point)) (x : ℝ)
    (address time : ℕ → ℕ) (C : ℕ)
    (bounded : ∀ i∈rootPath x rt, time (address i) ≤ C*((look i).time+1)) :
    let T := (rt.descend look (directedLower x) x).time
    VerticalFold.work time ((rootPath x rt).map address).reverse ≤ (C+51)*T ∧
      (rootPath x rt).length ≤ T := by
  have charged := work_bound (rootPath x rt) address time (fun i => (look i).time) C bounded
  have room : ((rootPath x rt).map (fun i => (look i).time)).sum + (rootPath x rt).length ≤
      (rt.descend look (directedLower x) x).time := by
    cases rt with
    | empty => exact Nat.zero_le _
    | live h t =>
      simpa only [rootPath, path_length,Nat.add_assoc,Sentinels.Symbolic.RecordKeys.Root.descend] using
        resident_cost look (directedLower x) x h t
  exact ⟨charged.trans (Nat.mul_le_mul_left _ room),by omega⟩

open IntervalTree.Sentinels IntervalTree.Sentinels.Symbolic

/-- On an epoch with the bootstrap's geometry, the pointer program returns
a right-active line of the full input. Its time is linear in the epoch
parameter j, including the represented resident calls and all path storage. -/
theorem epoch_phases {K H D j} {hp : Parametric.VerticalHeap H D} {S tag epoch}
    (geom : QueryRep j hp S tag epoch) (f : H → ℝ → TimeM ℕ (Option Point)) (q : Ratio)
    (model : ∀ {a B n}, hp.rep a B n → n≤j^4 →
      DirectionalAnswer B q.value (f a q.value).ret ∧ (f a q.value).time≤hp.factor*logBudget (j^4))
    (Q : Routine (15+K) 4) (s : Mem K) (address : ℕ → ℕ) (resident : ℕ → Finset Point)
    (time : ℕ → ℕ) (space C : ℕ)
    (rep : RootAt address s.base (Root.named tag epoch.tree.root))
    (n : s.base.reg 1 = .scalar q.num) (d : s.base.reg 2 = .scalar q.den)
    (sec : VerticalFold.Secondary Q
      (fun p => p ∈ (rootPath q.value (Root.named tag epoch.tree.root)).map address) resident s.heap time space)
    (stored : ∀ i ∈ rootPath q.value (Root.named tag epoch.tree.root),
      ∃ history ≤ j^4, hp.rep (epoch.db.heaps i).heap (resident (address i)) history)
    (clocks : ∀ i ∈ rootPath q.value (Root.named tag epoch.tree.root),
      time (address i) ≤ C*((f (epoch.db.heaps i).heap q.value).time+1)) :
    let T := 40 * ((36*hp.factor+13)*j)
    ∃ u ans, Phases Q s u (35+(C+79)*T) (s.size+T+space) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=s.heap := by
  let rt := Root.named tag epoch.tree.root
  let look := fun i => f (epoch.db.heaps i).heap q.value
  let ref := rt.descend look (directedLower q.value) q.value
  let T := 40*((36*hp.factor+13)*j)
  have ⟨ans,bound⟩ : DirectionalAnswer S q.value ref.ret ∧ ref.time ≤ T := by
    dsimp only [ref,rt]
    rw [Root.descend_named]
    exact geom.directional f q.value model
  have valid (i) (hi : i∈rootPath q.value rt) : DirectionalAnswer (resident (address i)) q.value (look i).ret := by
    obtain ⟨history,cap,ok⟩ := stored i hi
    exact (model ok cap).1
  obtain ⟨u,run,reply,heap⟩ := query_phases Q s address rt q look resident time space sec rep n d valid
  obtain ⟨w,l⟩ := budget rt look q.value address time C clocks
  have timeCap : 35 + 28*ref.time + VerticalFold.work time ((rootPath q.value rt).map address).reverse ≤
      35 + (C+79)*T := by
    calc
      _ ≤ 35 + 28*ref.time + (C+51)*ref.time := Nat.add_le_add_left w _
      _ = 35+(C+79)*ref.time := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
  refine ⟨u,ref.ret,run.mono timeCap ?_,reply,ans,heap⟩
  simp only [List.length_reverse,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add_left (l.trans bound) _) _

theorem query_epoch {K H D j} {hp : Parametric.VerticalHeap H D} {S tag epoch}
    (geom : QueryRep j hp S tag epoch) (f : H → ℝ → TimeM ℕ (Option Point)) (q : Ratio)
    (model : ∀ {a B n}, hp.rep a B n → n≤j^4 →
      DirectionalAnswer B q.value (f a q.value).ret ∧ (f a q.value).time≤hp.factor*logBudget (j^4))
    (Q : Routine (15+K) 4) (s : Mem K) (address : ℕ → ℕ) (resident : ℕ → Finset Point)
    (time : ℕ → ℕ) (space C : ℕ)
    (rep : RootAt address s.base (Root.named tag epoch.tree.root))
    (n : s.base.reg 1 = .scalar q.num) (d : s.base.reg 2 = .scalar q.den)
    (sec : VerticalFold.Secondary Q
      (fun p => p ∈ (rootPath q.value (Root.named tag epoch.tree.root)).map address) resident s.heap time space)
    (stored : ∀ i ∈ rootPath q.value (Root.named tag epoch.tree.root),
      ∃ history ≤ j^4, hp.rep (epoch.db.heaps i).heap (resident (address i)) history)
    (clocks : ∀ i ∈ rootPath q.value (Root.named tag epoch.tree.root),
      time (address i) ≤ C*((f (epoch.db.heaps i).heap q.value).time+1)) :
    let T := 40 * ((36*hp.factor+13)*j)
    ∃ u ans, (program Q).Runs s u (35+(C+79)*T) (s.size+T+space) ∧
      PointReply (K:=2) (VerticalFold.mergeMem u.base) ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=s.heap := by
  obtain ⟨u,ans,phases,rest⟩ := epoch_phases geom f q model Q s address resident time space C rep n d sec stored clocks
  exact ⟨u,ans,phases.runs _,rest⟩

end DCH.Primal.Physical.VerticalQueryMachine
