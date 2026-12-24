module

public import DCH.Hull.ChartIndex
import Mathlib.Tactic

/-! Link a resident query index into a tagged epoch's two physical
controllers. The vertical controller charges all outstanding path stacks,
including outer stacks which remain live during a nested lookup. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine IntervalTree Parametric Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic
open RecordKeys.VerticalPathMachine (rootPath Kept)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open VerticalFold (SmallReply smallPort)
open scoped Classical

variable {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}

def vLayout (k) := Fin.castLEEmb (show 15+k ≤ 3+(12+k) by omega)
def cLayout (k) := Fin.castLEEmb (show 16+k ≤ 3+(13+k) by omega)

def vertical (X : Index hp) : Routine (3+(12+X.kv)) 4 :=
  RegisterMap.program (VerticalQueryMachine.program
    (RegisterMap.program (follow X.vertical) (VerticalFold.secondaryLayout X.kv))) (vLayout X.kv)

def contact (X : Index hp) : Routine (3+(13+X.kc)) 4 :=
  RegisterMap.program (ContactQueryMachine.program
    (RegisterMap.program (follow X.contact) (ContactQueryMachine.secondaryLayout X.kc))) (cLayout X.kc)

private theorem vReply {k} {s : Store (15+k) 4} (reg : Fin (3+(12+k)) → Word) {a}
    (out : PointReply (K:=2) (VerticalFold.mergeMem s.base) a) :
    SmallReply (RegisterMap.store (vLayout k) reg s) a := by
  have slot (i : Fin 3) : (RegisterMap.store (vLayout k) reg s).reg (smallPort (12+k) i)=
      s.base.reg (Fin.castAdd 12 i) := RegisterMap.inside (vLayout k) reg s.reg (Fin.castAdd k (Fin.castAdd 12 i))
  cases a with
  | none => exact (slot 0).trans out
  | some p => exact ⟨(slot 0).trans out.1,(slot 1).trans out.2.1,(slot 2).trans out.2.2⟩

private theorem cReply {k} {s : Store (16+k) 4} (reg : Fin (3+(13+k)) → Word) {a}
    (out : PointReply (K:=7) s.base a) :
    SmallReply (RegisterMap.store (cLayout k) reg s) a := by
  have slot (i : Fin 3) : (RegisterMap.store (cLayout k) reg s).reg (smallPort (13+k) i)=
      s.base.reg (Fin.castAdd 13 i) := RegisterMap.inside (cLayout k) reg s.reg (Fin.castAdd k (Fin.castAdd 13 i))
  cases a with
  | none => exact (slot 0).trans out
  | some p => exact ⟨(slot 0).trans out.1,(slot 1).trans out.2.1,(slot 2).trans out.2.2⟩

private theorem ptr_put {k} (s : Store (3+k) 4) (w : Word) (j : Fin 3) (hne : j ≠ 0) :
    (s.put (smallPort k 0) w).reg (smallPort k j)=s.reg (smallPort k j) := by
  simp [Store.put,smallPort,hne]

/-- A full vertical call, using only the recursively stored indexes.
The term after the directory stack bound is the maximum additional stack
of a single child. -/
theorem vertical_epoch (X : Index hp) (dir : Stores.Directional hp) {j S tag e}
    (geom : QueryRep j hp.toVerticalHeap S tag e) (q : Ratio) (m : Store (3+(12+X.kv)) 4)
    (rep : Layer X j e tag m.heap (m.reg (smallPort _ 0)))
    (num : m.reg (smallPort _ 1)=.scalar q.num) (den : m.reg (smallPort _ 2)=.scalar q.den) :
    let T := 40*((36*hp.factor+13)*j)
    ∃ u ans, (vertical X).Runs m u (35+(X.price+2+79)*T)
      (m.size+T+X.price*logBudget (j^4)) ∧ u.heap=m.heap ∧ SmallReply u ans ∧
      DirectionalAnswer S q.value ans := by
  let rt := RecordKeys.Root.named tag e.tree.root
  let path := rootPath q.value rt
  let s := RegisterMap.gather (vLayout X.kv) m
  let f := fun (a : H) (x : ℝ) =>
    (⟨(hp.vertical a x).ret,logBudget (j^4)⟩ : TimeM ℕ (Option Point))
  have model {a B n} (h : hp.rep a B n) (_ : n≤j^4) :
      DirectionalAnswer B q.value (f a q.value).ret ∧
      (f a q.value).time ≤ hp.factor*logBudget (j^4) :=
    ⟨dir h _,Nat.le_mul_of_pos_left _ X.positive⟩
  obtain ⟨addr,res,tree,nodes⟩ := rep
  let space := X.price*logBudget (j^4)
  let time := fun _ : ℕ => space+2
  have sec : VerticalFold.Lookup (follow X.vertical)
      (fun i => i∈path.map addr) res s.heap time space := by
    intro z i n d loc pos kept ptr x y
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp loc
    obtain ⟨b,cap,valid,hdr,read,ok⟩ := nodes k (.inl ⟨q.value,hk⟩)
    let u := z.put (smallPort X.kv 0) (hdr 1)
    have init : X.At u.heap (u.reg (smallPort X.kv 0)) (e.db.heaps k).heap (res (addr k)) := by
      simpa only [u,Store.put,Function.update_self] using X.mono ok (show Kept m.heap z.heap from kept)
    obtain ⟨t,a,go,rest⟩ := X.vertical_runs u ⟨n,d,pos⟩ valid init
      ((ptr_put z _ 1 (by decide)).trans x) ((ptr_put z _ 2 (by decide)).trans y)
    have le : X.price*logBudget b ≤ space := Nat.mul_le_mul_left _ (Rebuild.logBudget_mono cap)
    exact ⟨t,a,follow_runs ptr (kept _ _ read) (go.mono le (Nat.add_le_add_left le _)),rest⟩
  have stored (i) (hi : i∈path) : ∃ n ≤ j^4, hp.rep (e.db.heaps i).heap (res (addr i)) n := by
    obtain ⟨n,cap,valid,_⟩ := nodes i (.inl ⟨q.value,hi⟩)
    exact ⟨n,cap,valid⟩
  have clocks (i) (_ : i∈path) : time (addr i) ≤
      (X.price+2)*((f (e.db.heaps i).heap q.value).time+1) := by
    change X.price*logBudget (j^4)+2 ≤ (X.price+2)*(logBudget (j^4)+1)
    rw [Nat.add_mul,Nat.mul_add]
    omega
  have root : VerticalQueryMachine.RootAt addr s.base rt :=
    Directory.atRoot (VerticalQueryMachine.low s.base) tree
  obtain ⟨u,a,run,out,ans,heap⟩ := VerticalQueryMachine.query_epoch geom f q model _ s addr res
    time space (X.price+2) root num den (VerticalFold.install_secondary sec) stored clocks
  have go := RegisterMap.runs _ (vLayout X.kv) m.reg run
  rw [show RegisterMap.store (vLayout X.kv) m.reg s=m from RegisterMap.store_gather ..] at go
  exact ⟨_,a,go,heap,vReply _ out,ans⟩

/-- The exact returned candidate and the clock of this particular
adaptive search survive composition. No heap cells are allocated. -/
theorem contact_epoch (X : Index hp) {j e tag} (q : Point) (m : Store (3+(13+X.kc)) 4)
    (rep : Layer X j e tag m.heap (m.reg (smallPort _ 0)))
    (x : m.reg (smallPort _ 1)=.scalar q.1) (y : m.reg (smallPort _ 2)=.scalar q.2) :
    let ref := e.tree.root.contact (fun i => hp.contact (e.db.heaps i).heap q) q none
    ∃ u, (contact X).Runs m u (20+(X.price+2+68)*ref.time) m.size ∧
      u.heap=m.heap ∧ SmallReply u ref.ret := by
  let rt := RecordKeys.Root.named tag e.tree.root
  let look := fun i => hp.contact (e.db.heaps i).heap q
  let ids := ContactQueryMachine.rootVisits look q rt
  let s := RegisterMap.gather (cLayout X.kc) m
  let time := fun i => X.price*((look i).time+1)+2
  obtain ⟨addr,res,tree,nodes⟩ := rep
  have sec : ContactQueryMachine.Secondary
      (RegisterMap.program (follow X.contact) (ContactQueryMachine.secondaryLayout X.kc))
      addr s.heap q look ids time 0 := by
    apply ContactQueryMachine.install_secondary
    intro z i hi same ptr a b
    obtain ⟨n,_,valid,hdr,read,ok⟩ := nodes i (.inr ⟨q,hi⟩)
    let u := z.put (smallPort X.kc 0) (hdr 1)
    have init : X.At u.heap (u.reg (smallPort X.kc 0)) (e.db.heaps i).heap (res (addr i)) := by
      have kept : Kept m.heap z.heap := fun _ _ rd => same.symm ▸ rd
      simpa only [u,Store.put,Function.update_self] using X.mono ok kept
    obtain ⟨t,go,rest⟩ := X.contact_runs u q valid init
      ((ptr_put z _ 1 (by decide)).trans a) ((ptr_put z _ 2 (by decide)).trans b)
    have rd : z.heap.lookup (addr i)=some hdr := same.symm ▸ read
    exact ⟨t,follow_runs (space:=0) ptr rd go,rest⟩
  have clocks (i) (_ : i∈ids) : time i ≤ (X.price+2)*((look i).time+1) := by
    dsimp only [time]
    rw [Nat.add_mul]
    omega
  have root : RecordKeys.VerticalPathMachine.RootRep addr (ContactQueryMachine.low s.base) rt :=
    Directory.atRoot (ContactQueryMachine.low s.base) tree
  obtain ⟨u,run,heap,out⟩ := ContactQueryMachine.query _ s addr rt q look time 0 (X.price+2)
    sec clocks root ⟨x,y⟩
  have go := RegisterMap.runs _ (cLayout X.kc) m.reg run
  rw [show RegisterMap.store (cLayout X.kc) m.reg s=m from RegisterMap.store_gather ..] at go
  dsimp only
  rw [← RecordKeys.Root.contact_named tag]
  exact ⟨_,go,heap,cReply _ out⟩

end DCH.Primal.Physical.ChartIndex
