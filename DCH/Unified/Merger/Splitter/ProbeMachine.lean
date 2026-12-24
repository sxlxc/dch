module
public import DCH.Unified.Merger.Splitter.ProbePublic
public import DCH.Unified.Merger.Splitter.ProbeIndex
public import DCH.Unified.Merger.Splitter.ProbeRetry
public import DCH.Unified.Merger.Splitter.ProbeTransfer
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Ten-field protected splitter queries. The oracle-only entry point
`queryRoutine` follows the resident decision rows. The combined entry point
`probeMachine` also reconstructs the numerical rank on success. Its second
register bank holds the scalar cutoffs for the two colorings. The decision
rows cache the exact item addresses, so the last leaf read needs no rank
to pointer conversion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

open OracleArray.ProbeTree OracleArray.ProbeTree.Interval Scalar

abbrev ProbeMem := Store 64 10

def upper : Fin 32 ↪ Fin 64 :=
  ⟨Fin.natAdd 32,fun _ _ e => Fin.ext (by have := congrArg Fin.val e;simp at this;omega)⟩

def readCandidate : Step 64 10 := .seq (.read 21 lowField 2) (.read 21 payloadField 3)

def probeMachine (colorRoutine : Code) : Routine 64 10 :=
  Routine.seq 27 ((queryRoutine colorRoutine).bank 32) <|
    Routine.branch (.equal 21 27) (.skip 64 10)
      (Routine.seq 27 (RegisterMap.program repeatedProbeRoutine upper) (readCandidate.toRoutine 27))

private theorem low_reg (s : Mem) (e : Fin 32 → Word) (j : Fin 32) :
    (s.extend e).reg (Fin.castAdd 32 j) = s.reg j := by simp [Store.extend]

private theorem splitBank {s a t : Mem} {w : ℕ}
    (heap : s.heap = a.heap) (run : repeatedProbeRoutine.Runs a t w (a.size+w)) :
    ∃ u, (RegisterMap.program repeatedProbeRoutine upper).Runs (s.extend a.reg) u w (a.size+w) ∧
      u.heap = t.heap ∧ u.reg 28 = s.reg 28 ∧ u.reg 21 = s.reg 21 ∧ u.reg (upper (port 15)) = t.reg (port 15) := by
  let z := s.extend a.reg
  have gather : RegisterMap.gather upper z = a := by
    cases a
    simp [z,RegisterMap.gather,Store.extend,upper,Function.comp_def,heap]
    funext i
    exact Fin.addCases_right (motive:=fun _ => Word) (left:=s.reg) (n:=32) i
  have r := RegisterMap.runs repeatedProbeRoutine upper z.reg run
  have ini : RegisterMap.store upper z.reg a = z :=
    (congrArg (RegisterMap.store upper z.reg) gather.symm).trans (RegisterMap.store_gather ..)
  rw [ini] at r
  refine ⟨_,r,rfl,?_,?_,RegisterMap.inside upper z.reg t.reg (port 15)⟩
  · exact (RegisterMap.outside upper z.reg t.reg (i:=28)
      (fun j eq => by have e : 32+j.val = 28 := congrArg Fin.val eq;omega)).trans (low_reg s a.reg 28)
  exact (RegisterMap.outside upper z.reg t.reg (i:=21)
    (fun j eq => by have e : 32+j.val = 21 := congrArg Fin.val eq;omega)).trans (low_reg s a.reg 21)

variable {ι : Type} {links : Links ι ℕ} {L : Layout links} {w : Span L}
    {old new : ProtectedColoring w.size} {prev now : ι → Bool × Bool}
    {valid : Word → Prop} {st : OracleArray.State old} {root phi : ℕ} {owned frame : Rows}
    {s : Mem} {xs : List FingerTree24Mut.Item} {test : Word → Bool × Bool} {color : Code} {cost : ℕ}

theorem probeMachine_pause {e : Fin 32 → Word}
    (a : ClosedRep s xs valid st root phi owned frame)
    (oracle : ReadsColor (Scan.Direct s.heap valid) color test cost)
    (keys : Ranked L) (ports : Ports L) (block : Interval.Closed w old) (hm : old.Shrinks new)
    (before : Local w old prev) (after : Local w new now)
    (f : OracleArray.Oracle new) (marks : ∀ j, test (leafAddr xs j) = f.read j)
    {next : OracleArray.State new} {cover : ∀ i, ¬new.Uncolored i}
    (seen : ((st.shrink hm).query f).reply = .pause next cover) :
    ∃ t work next' fee,
      (probeMachine color).Runs (s.extend e) (t.extend e) work s.size ∧
      t.heap = s.heap ∧ t.reg 28 = s.reg 28 ∧ t.reg 21 = .nil ∧ ClosedRep t xs valid next root phi owned frame ∧
      physical ports block hm prev now = (.pause next',fee) ∧ fee+next'.energy ≤ block.energy+1 ∧
      work+(2*cost+34)*(2*st.moves) = (2*cost+34)*(2*(next.moves+1))+5 := by
  obtain ⟨t,k,next',fee,run,heap,stable,out,rep,eq,credit,paid⟩ :=
    physical_pause_runs a oracle keys ports block hm before after f marks seen
  have go : (Comparison.equal 21 27).target (t.extend e) = some true := by
    have l : (t.extend e).reg 21 = .nil := (low_reg t e 21).trans out
    have r : (t.extend e).reg 27 = .nil := (low_reg t e 27).trans rep.nil
    simp [Comparison.target,l,r]
  have size : (t.extend e).size = s.size := by change t.size = _;rw [Store.size,heap];rfl
  refine ⟨t,k+1+(0+1),next',fee,?_,heap,stable,out,rep,eq,credit,by omega⟩
  unfold probeMachine
  exact (Routine.seq_runs 27 ((queryRoutine color).bank_runs e run)
    (Routine.branch_runs go (Routine.skip_runs _))).mono le_rfl (by simp [size])

theorem probeMachine_split {v : Regs} {k : ℕ} {aux : Mem}
    (a : ClosedRep s xs valid st root phi owned frame)
    (oracle : ReadsColor (Scan.Direct s.heap valid) color test cost)
    (keys : Ranked L) (ports : Ports L) (block : Interval.Closed w old) (hm : old.Shrinks new)
    (before : Local w old prev) (after : Local w new now)
    (f : OracleArray.Oracle new) (marks : ∀ j, test (leafAddr xs j) = f.read j)
    (bank : Enc s.heap aux v [] []) (thresholds : Input old new k v)
    {i : ℕ} {hit : new.Uncolored i} (seen : ((st.shrink hm).query f).reply = .split i hit) :
    let limit := SplitterTree.limit w.size i
    ∃ t work it fee,
      (probeMachine color).Runs (s.extend aux.reg) t work (s.size+2112*limit+4224) ∧
      t.heap = s.heap ∧ t.reg 28 = s.reg 28 ∧ xs[i-1]? = some it ∧ t.reg 21 = .ptr it.addr ∧
      t.reg 2 = .scalar it.key ∧ t.reg 3 = it.payload ∧ t.reg (upper (port 15)) = .scalar i ∧
      (repeated ports block.ends prev now (2*w.size+8) 1).1 = some i ∧
      physical ports block hm prev now =
        (.split (Interval.find links (w.base+i-1) L.rootHeight block.ends.first block.ends.last).1,fee) ∧
      block.position.moves+fee ≤ 1158*limit+2321 ∧
      work ≤ (2*cost+34)*(4*limit+4)+2112*limit+4233 := by
  obtain ⟨u,j,leaf,fee,it,row,scan,hu,right,stable,ptr,idx,lk,key,pay,eq,_,_,paid,bound⟩ :=
    physical_split_runs a oracle keys ports block hm before after f marks seen
  obtain ⟨need,path,lim,_⟩ := Replay.success a.history hm f seen
  obtain ⟨z,r,retry,hz,rank,found,cost'⟩ :=
    repeated_eq_rank bank thresholds keys ports block.ends hm before after path lim hit
  have ha := bank.clear
  obtain ⟨y,high,hy,keep,py,ry⟩ := splitBank (hu.trans ha.symm) retry
  have go : (Comparison.equal 21 27).target (u.extend aux.reg) = some false := by
    have l : (u.extend aux.reg).reg 21 = .ptr it.addr := (low_reg u aux.reg 21).trans ptr
    have r' : (u.extend aux.reg).reg 27 = .nil := (low_reg u aux.reg 27).trans right
    simp [Comparison.target,l,r']
  have yh := hy.trans hz
  have yp := py.trans ptr
  have read : y.heap.lookup it.addr = some row := by rw [yh,←hu];exact lk
  let t := (y.put 2 (.scalar it.key)).put 3 it.payload
  have last : (readCandidate.toRoutine 27).Runs y t 3 y.size :=
    (Step.sound _ _ (by simp +decide [readCandidate,Step.exec,yp,read,key,pay,t,Store.put])).1
  have leafEq : leaf = (Interval.find links (w.base+i-1) L.rootHeight block.ends.first block.ends.last).1 := by
    unfold physical at eq
    dsimp only at eq
    rw [found] at eq
    split at eq <;> simp_all only [Prod.mk.injEq,reduceCtorEq,false_and,Interval.Outcome.split.injEq]
  have us : (u.extend aux.reg).size = s.size := by change u.size = _;rw [Store.size,hu];rfl
  have ys : y.size = s.size := by rw [Store.size,yh];rfl
  have aus : aux.size = s.size := by rw [Store.size,ha];rfl
  refine ⟨t,j+1+(r+1+3+1),it,fee,?_,yh,?_,idx,?_,?_,?_,?_,found,by rwa [←leafEq],paid,by omega⟩
  · unfold probeMachine
    refine (Routine.seq_runs 27 ((queryRoutine color).bank_runs aux.reg scan)
      (Routine.branch_runs go (Routine.seq_runs 27 high last))).mono le_rfl ?_
    omega
  · have preserved : y.reg 28 = s.reg 28 := keep.trans stable
    change t.reg 28 = _
    simp +decide [t,Store.put,preserved]
  · simp +decide [t,Store.put,yp]
  · simp +decide [t,Store.put]
  · simp [t,Store.put]
  · change t.reg 47 = _
    have ur : y.reg 47 = .scalar i := ry.trans rank
    simp +decide [t,Store.put,ur]

end DCH.Unified.Merger.Splitter
