module
public import DCH.Unified.Merger.SplitterFast.GrowLeft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

def growRight : Code :=
  Routine.branch (.equal 0 27) startOne <|
    Routine.seq 27 (Assignment.routine (.copy 25 1) 10) <|
    Routine.seq 27 (insertAfterRoutine.bank 8) <|
    Assignment.routine (.copy 1 25) 10

theorem growRight_runs {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    {k : ℝ} {v : Word} (a : Ready s xs p h f)
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ i ∈ xs, i.key < k) :
    ∃ t b q g work, growRight.Runs s t work (f.keys.card + 2 * (xs.length+1) + 1) ∧
      Ready t (xs ++ [⟨b,k,v⟩]) q g f ∧ (t.reg 31 = s.reg 31 ∧ t.reg 30 = s.reg 30) ∧
      work + C_pot_ins*q ≤ C_pot_ins*p + extendCost := by
  unfold growRight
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
  obtain ⟨ys,i,rfl⟩ : ∃ ys i, xs = ys ++ [i] := by
    exact ⟨xs.dropLast,xs.getLast e,(List.dropLast_append_getLast e).symm⟩
  have finger : s.reg 25 = .ptr i.addr := by
    rw [a.right,lastPtr,List.getLast?_append];simp [optPtr]
  let u := s.put 1 (s.reg 25)
  have cp : (Assignment.routine (.copy 25 1) 10).Runs s u 1 s.size := Assignment.runs rfl
  have ip : u.reg 1 = .ptr i.addr := by simp [u,Store.put,finger]
  have lt := ord i (by simp)
  obtain ⟨t,g,r',b,q,w,run,hh,hd,rr,ii,_,model,fee,ts⟩ := insertAfterRoutine_runs
    (u.base (R:=24) (K:=8)) h f r ys [] i p k v a.heap a.disj
    (show u.reg 0 = _ from by simp +decide [u,Store.put,root]) ip
    (show u.reg 2 = _ from by simp +decide [u,Store.put,key])
    (show u.reg 3 = _ from by simp +decide [u,Store.put,pay])
    (by simpa using m) lt (by simp)
  obtain ⟨y,br,hy,ry,iy,keep⟩ := bank24 (s:=u) run
  let z := y.put 25 (y.reg 1)
  have cp' : (Assignment.routine (.copy 1 25) 10).Runs y z 1 y.size := Assignment.runs rfl
  have yz : y.size = t.size := by rw [Store.size,hy];rfl
  have main := Routine.seq_runs 27 cp (Routine.seq_runs 27 br cp')
  refine ⟨z,b,q,g,1+1+(w+1+1)+1,?_,?_,?_,by unfold extendCost;omega⟩
  · refine (Routine.branch_runs test main).mono le_rfl ?_
    simp only [List.length_append,List.length_cons,List.length_nil] at sz ts ⊢
    omega
  · refine ⟨?_,hy.trans hh,hd,?_,?_,?_,?_⟩
    · simp +decide [Store.put,z,ry,rr]
      exact .live (by simpa using model)
    all_goals simp +decide [z,Store.put,iy,ii,
      keep 24 (by decide),keep 27 (by decide),keep 28 (by decide),u,a.null,a.unit,
      a.left,firstPtr,lastPtr,optPtr,List.getLast?_append]
  · simp +decide [Store.put,z,keep 31 (by decide),u,keep 30 (by decide)]
