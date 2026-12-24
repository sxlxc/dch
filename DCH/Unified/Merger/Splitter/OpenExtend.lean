module
public import DCH.Unified.Merger.Splitter.OpenCore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

def increment : Code := Assignment.routine (.arithmetic .add 26 28 26) 10

def extendCost := createSingletonStep.cost + C_pot_ins + C_ins_after + C_ins_before + 16

theorem emptyInv {s : Mem} {p : ℕ} {h f : Rows} (a : OpenTreeRep s [] p h f) :
    s.reg 0 = .nil ∧ p = 0 ∧ h = ∅ ∧ s.heap = f := by
  have b := a.shape
  generalize eq : s.reg 0 = w at b
  cases b with
  | empty => exact ⟨rfl,rfl,rfl,by simpa using a.heap⟩
  | live m => exact (m.nonempty rfl).elim

theorem incRun (s : Mem) (n : ℕ) (c : s.reg 26 = .scalar n) (o : s.reg 28 = .scalar 1) :
    increment.Runs s (s.put 26 (.scalar ↑(n+1))) 1 s.size := by
  apply Assignment.runs
  simp [Assignment.eval,c,o,Arithmetic.eval]

def singleton : Code :=
  Routine.seq 27 (createSingletonRoutine.bank 8)
    (Routine.seq 27 ((Step.seqList (R:=32) (F:=10) [.copy 1 24,.copy 1 25]).toRoutine 27) increment)

theorem singleton_runs {s : Mem} {p : ℕ} {h f : Rows} {k : ℝ} {v : Word}
    (a : OpenTreeRep s [] p h f) (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) :
    ∃ t b g, singleton.Runs s t (createSingletonStep.cost+6) (f.keys.card+2) ∧
      OpenTreeRep t [⟨b,k,v⟩] 1 g f ∧ (t.reg 31 = s.reg 31 ∧ t.reg 30 = s.reg 30) := by
  obtain ⟨_,_,_,heap⟩ := emptyInv a
  obtain ⟨t,g,r,b,run,hh,hd,rr,ii,m,_⟩ := createSingletonRoutine_runs
    (s.base (R:=24) (K:=8)) f k v heap key pay
  obtain ⟨u,br,hu,ru,iu,keep⟩ := bank24 (s:=s) run
  let z := (u.put 24 (u.reg 1)).put 25 (u.reg 1)
  have cp : ((Step.seqList (R:=32) (F:=10) [.copy 1 24,.copy 1 25]).toRoutine 27).Runs u z 3 u.size :=
    (Step.sound _ _ (by simp +decide [Step.seqList,Step.exec,Store.put,z])).1
  have inc := incRun z 0 (by simp +decide [z, Store.put,keep 26 (by decide),a.count])
    (by simp +decide [z,Store.put,keep 28 (by decide),a.unit])
  have sz : u.size ≤ f.keys.card+2 := by
    rw [Store.size,hu,hh,rows_union_card hd]
    have := m.card_le
    simp at this
    omega
  have ss : s.size = f.keys.card := by rw [Store.size,heap]
  have zs : z.size = u.size := rfl
  refine ⟨_,b,g,(Routine.seq_runs 27 br (Routine.seq_runs 27 cp inc)).mono le_rfl
    (by change max (s.size+2) (max u.size z.size) ≤ _;omega),?_,?_⟩
  · refine ⟨?_,hu.trans hh,hd,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [z,Store.put,ru,rr,iu,ii,firstPtr,lastPtr,optPtr,
        keep 27 (by decide),keep 28 (by decide),a.null,a.unit]
    exact .live m
  · simp +decide [Store.put,z,keep 31 (by decide),keep 30 (by decide)]

def extendLeftRoutine : Code :=
  Routine.branch (.equal 0 27) singleton <|
    Routine.seq 27 (Assignment.routine (.copy 24 1) 10) <|
    Routine.seq 27 (insertBeforeRoutine.bank 8) <|
    Routine.seq 27 (Assignment.routine (.copy 1 24) 10) increment

theorem extendLeftRoutine_runs {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    {k : ℝ} {v : Word} (a : OpenTreeRep s xs p h f)
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ i ∈ xs, k < i.key) :
    ∃ t b q g work, extendLeftRoutine.Runs s t work (f.keys.card + 2 * (xs.length+1) + 1) ∧
      OpenTreeRep t (⟨b,k,v⟩ :: xs) q g f ∧ (t.reg 31 = s.reg 31 ∧ t.reg 30 = s.reg 30) ∧
      work + C_pot_ins*q ≤ C_pot_ins*p + extendCost := by
  unfold extendLeftRoutine
  have sz := a.size_le
  by_cases e : xs = []
  · subst xs
    obtain ⟨t,b,g,run,rep,keep⟩ := singleton_runs a key pay
    have test : (Comparison.equal 0 27).target s = some true := by
      simp [Comparison.target,(emptyInv a).1,a.null]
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
  have cnt : z.reg 26 = .scalar (i :: ys).length := by
    simpa +decide [z,Store.put,keep 26 (by decide),u] using a.count
  have inc := incRun z _ cnt (by
    simp +decide [z,Store.put,keep 28 (by decide),u,a.unit])
  have yz : y.size = t.size := by rw [Store.size,hy];rfl
  have zz : z.size = y.size := rfl
  have main := Routine.seq_runs 27 cp (Routine.seq_runs 27 br (Routine.seq_runs 27 cp' inc))
  refine ⟨z.put 26 (.scalar ↑((i::ys).length+1)),b,q,g,1+1+(w+1+(1+1+1))+1,?_,?_,?_,by unfold extendCost;omega⟩
  · refine (Routine.branch_runs test main).mono le_rfl ?_
    simp only [List.length_cons,List.length_nil] at sz ts ⊢
    omega
  · refine ⟨?_,hy.trans hh,hd,?_,?_,?_,?_,?_⟩
    · simp +decide [Store.put,z,ry,rr]
      exact .live (by simpa using model)
    all_goals simp +decide [z,Store.put,iy,ii,
      keep 25 (by decide),keep 27 (by decide),keep 28 (by decide),u,a.null,a.unit,
      a.right,firstPtr,lastPtr,optPtr]
  · simp +decide [Store.put,z,keep 31 (by decide),u,keep 30 (by decide)]

def extendRightRoutine : Code :=
  Routine.branch (.equal 0 27) singleton <|
    Routine.seq 27 (Assignment.routine (.copy 25 1) 10) <|
    Routine.seq 27 (insertAfterRoutine.bank 8) <|
    Routine.seq 27 (Assignment.routine (.copy 1 25) 10) increment

theorem extendRightRoutine_runs {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    {k : ℝ} {v : Word} (a : OpenTreeRep s xs p h f)
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ i ∈ xs, i.key < k) :
    ∃ t b q g work, extendRightRoutine.Runs s t work (f.keys.card + 2 * (xs.length+1) + 1) ∧
      OpenTreeRep t (xs ++ [⟨b,k,v⟩]) q g f ∧ (t.reg 31 = s.reg 31 ∧ t.reg 30 = s.reg 30) ∧
      work + C_pot_ins*q ≤ C_pot_ins*p + extendCost := by
  unfold extendRightRoutine
  have sz := a.size_le
  by_cases e : xs = []
  · subst xs
    obtain ⟨t,b,g,run,rep,keep⟩ := singleton_runs a key pay
    have test : (Comparison.equal 0 27).target s = some true := by
      simp [Comparison.target,(emptyInv a).1,a.null]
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
  have cnt : z.reg 26 = .scalar (ys ++ [i]).length := by
    simpa +decide [z,Store.put,keep 26 (by decide),u] using a.count
  have inc := incRun z _ cnt (by
    simp +decide [z,Store.put,keep 28 (by decide),u,a.unit])
  have yz : y.size = t.size := by rw [Store.size,hy];rfl
  have zz : z.size = y.size := rfl
  have main := Routine.seq_runs 27 cp (Routine.seq_runs 27 br (Routine.seq_runs 27 cp' inc))
  refine ⟨z.put 26 (.scalar ↑((ys++[i]).length+1)),b,q,g,1+1+(w+1+(1+1+1))+1,?_,?_,?_,by unfold extendCost;omega⟩
  · refine (Routine.branch_runs test main).mono le_rfl ?_
    simp only [List.length_append,List.length_cons,List.length_nil] at sz ts ⊢
    omega
  · refine ⟨?_,hy.trans hh,hd,?_,?_,?_,?_,?_⟩
    · simp +decide [Store.put,z,ry,rr]
      exact .live (by simpa using model)
    all_goals simp +decide [z,Store.put,iy,ii,
      keep 24 (by decide),keep 27 (by decide),keep 28 (by decide),u,a.null,a.unit,
      a.left,firstPtr,lastPtr,optPtr,List.getLast?_append]
    ring
  · simp +decide [Store.put,z,keep 31 (by decide),u,keep 30 (by decide)]

end DCH.Unified.Merger.Splitter
