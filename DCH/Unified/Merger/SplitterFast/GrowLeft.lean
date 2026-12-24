module
public import DCH.Unified.Merger.SplitterFast.Ready
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

theorem emptyShape {s : Mem} {p : ℕ} {h f : Rows} (a : Ready s [] p h f) :
    s.reg 0 = .nil ∧ p = 0 ∧ h = ∅ ∧ s.heap = f := by
  have b := a.shape
  generalize eq : s.reg 0 = w at b
  cases b with
  | empty => exact ⟨rfl,rfl,rfl,by simpa using a.heap⟩
  | live m => exact (m.nonempty rfl).elim

def startOne : Code :=
  Routine.seq 27 (createSingletonRoutine.bank 8)
    ((Step.seqList (R:=32) (F:=10) [.copy 1 24,.copy 1 25]).toRoutine 27)

theorem startOne_runs {s : Mem} {p : ℕ} {h f : Rows} {k : ℝ} {v : Word}
    (a : Ready s [] p h f) (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) :
    ∃ t b g, startOne.Runs s t (createSingletonStep.cost+6) (f.keys.card+2) ∧
      Ready t [⟨b,k,v⟩] 1 g f ∧ (t.reg 31 = s.reg 31 ∧ t.reg 30 = s.reg 30) := by
  obtain ⟨_,_,_,heap⟩ := emptyShape a
  obtain ⟨t,g,r,b,run,hh,hd,rr,ii,m,_⟩ := createSingletonRoutine_runs
    (s.base (R:=24) (K:=8)) f k v heap key pay
  obtain ⟨u,br,hu,ru,iu,keep⟩ := bank24 (s:=s) run
  let z := (u.put 24 (u.reg 1)).put 25 (u.reg 1)
  have cp : ((Step.seqList (R:=32) (F:=10) [.copy 1 24,.copy 1 25]).toRoutine 27).Runs u z 3 u.size :=
    (Step.sound _ _ (by simp +decide [Step.seqList,Step.exec,Store.put,z])).1
  have sz : u.size ≤ f.keys.card+2 := by
    rw [Store.size,hu,hh,rows_union_card hd]
    have := m.card_le
    simp at this
    omega
  have ss : s.size = f.keys.card := by rw [Store.size,heap]
  refine ⟨_,b,g,(Routine.seq_runs 27 br cp).mono (by omega)
    (by change max (s.size+2) u.size ≤ _;omega),?_,?_⟩
  · refine ⟨?_,hu.trans hh,hd,?_,?_,?_,?_⟩ <;>
      simp +decide [z,Store.put,ru,rr,iu,ii,firstPtr,lastPtr,optPtr,
        keep 27 (by decide),keep 28 (by decide),a.null,a.unit]
    exact .live m
  · simp +decide [Store.put,z,keep 31 (by decide),keep 30 (by decide)]

def growLeft : Code :=
  Routine.branch (.equal 0 27) startOne <|
    Routine.seq 27 (Assignment.routine (.copy 24 1) 10) <|
    Routine.seq 27 (insertBeforeRoutine.bank 8) <|
    Assignment.routine (.copy 1 24) 10

theorem growLeft_runs {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    {k : ℝ} {v : Word} (a : Ready s xs p h f)
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ i ∈ xs, k < i.key) :
    ∃ t b q g work, growLeft.Runs s t work (f.keys.card + 2 * (xs.length+1) + 1) ∧
      Ready t (⟨b,k,v⟩ :: xs) q g f ∧ (t.reg 31 = s.reg 31 ∧ t.reg 30 = s.reg 30) ∧
      work + C_pot_ins*q ≤ C_pot_ins*p + extendCost := by
  unfold growLeft
  have sz := a.size_le
  by_cases e : xs = []
  · subst xs
    obtain ⟨t,b,g,run,rep,keep⟩ := startOne_runs a key pay
    have test : (Comparison.equal 0 27).target s = some true := by
      simp [Comparison.target,(emptyShape a).1,a.null]
    simp only [List.length_nil] at sz ⊢
    refine ⟨t,b,1,g,createSingletonStep.cost+6+1,?_,rep,keep,by unfold extendCost;omega⟩
    exact (Routine.branch_runs test run).mono le_rfl (by omega)
  obtain ⟨r,_,_,root,_,_,m,_⟩ := a.tree e
  have test : (Comparison.equal 0 27).target s = some false := by
    simp [Comparison.target,root,a.null]
  obtain ⟨i,ys,rfl⟩ : ∃ i ys, xs = i :: ys := by
    cases xs with | nil => contradiction | cons i ys => exact ⟨i,ys,rfl⟩
  have finger : s.reg 24 = .ptr i.addr := by
    rw [a.left,firstPtr];rfl
  let u := s.put 1 (s.reg 24)
  have cp : (Assignment.routine (.copy 24 1) 10).Runs s u 1 s.size := Assignment.runs rfl
  have ip : u.reg 1 = .ptr i.addr := by simp [u,Store.put,finger]
  have lt := ord i (by simp)
  obtain ⟨t,g,r',b,q,w,run,hh,hd,rr,ii,_,model,fee,ts⟩ := insertBeforeRoutine_runs
    (u.base (R:=24) (K:=8)) h f r [] ys i p k v a.heap a.disj
    (show u.reg 0 = _ from by simp +decide [u,Store.put,root]) ip
    (show u.reg 2 = _ from by simp +decide [u,Store.put,key])
    (show u.reg 3 = _ from by simp +decide [u,Store.put,pay])
    (by simpa using m) (by simp) lt
  obtain ⟨y,br,hy,ry,iy,keep⟩ := bank24 (s:=u) run
  let z := y.put 24 (y.reg 1)
  have cp' : (Assignment.routine (.copy 1 24) 10).Runs y z 1 y.size := Assignment.runs rfl
  have yz : y.size = t.size := by rw [Store.size,hy];rfl
  have main := Routine.seq_runs 27 cp (Routine.seq_runs 27 br cp')
  refine ⟨z,b,q,g,1+1+(w+1+1)+1,?_,?_,?_,by unfold extendCost;omega⟩
  · refine (Routine.branch_runs test main).mono le_rfl ?_
    simp only [List.length_cons,List.length_nil] at sz ts ⊢
    omega
  · refine ⟨?_,hy.trans hh,hd,?_,?_,?_,?_⟩
    · simp +decide [Store.put,z,ry,rr]
      exact .live (by simpa using model)
    all_goals simp +decide [z,Store.put,iy,ii,
      keep 25 (by decide),keep 27 (by decide),keep 28 (by decide),u,a.null,a.unit,
      a.right,firstPtr,lastPtr,optPtr]
  · simp +decide [Store.put,z,keep 31 (by decide),u,keep 30 (by decide)]
