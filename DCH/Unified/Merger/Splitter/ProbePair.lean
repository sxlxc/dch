module
public import DCH.Unified.Merger.Splitter.OpenOps
public import DCH.Splitter.ProbePhysical
public import DCH.Splitter.ProbeDynamicStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree OracleArray.ProbeTree.Junction

/-- A handle is read through a physical item address. Nil and scalar
sentinels carry their own logical handles. -/
def Points (h : Rows) : Word → Word → Prop
  | .ptr a, v => ∃ r, h.lookup a = some r ∧ r payloadField = v
  | .nil, v => v = .nil
  | .scalar x, v => v = .scalar x

def bitWord (x : Bool) : Word := if x then .scalar 1 else .nil

/-- The oracle may use registers 1--19. A call sees the actual item pointer
in register 1 and returns red and blue in registers 2 and 3. -/
def ReadsColor (rel : Rows → Word → Word → Prop) (colorRoutine : Code) (test : Word → Bool × Bool) (cost : ℕ) : Prop :=
  ∀ s : Mem, ∀ x, rel s.heap (s.reg 1) x →
    ∃ t, colorRoutine.Runs s t cost s.size ∧ t.heap = s.heap ∧
      t.reg 2 = bitWord (test x).1 ∧ t.reg 3 = bitWord (test x).2 ∧
      ∀ j : Fin 32, j.val ≤ 1 ∨ 20 ≤ j.val → t.reg j = s.reg j

abbrev ColorSpec := ReadsColor Points

def other (s : Mem) := if s.reg 31 = .nil then s.reg 30 else s.reg 31

def savePair : Micro :=
  .seqList [.copy 2 22,.copy 3 23,.ifEq 31 27 (.copy 30 1) (.copy 31 1)]

/-- 29 denotes a right turn, 21 is the selected pointer or nil on pause.
A left turn is tagged with scalar zero in 29. -/
def decidePair : Micro :=
  .seq (.const 1 20)
    (.ifEq 22 27
      (.ifEq 23 27 (.seq (.clear 29) (.copy 25 21))
        (.ifEq 2 27 (.ifEq 3 27 (.seq (.clear 29) (.copy 1 21)) (.seq (.const 0 29) (.clear 21)))
          (.seq (.const 0 29) (.clear 21))))
      (.ifEq 3 27 (.ifEq 2 27 (.seq (.clear 29) (.copy 1 21))
        (.seq (.copy 20 29) (.clear 21))) (.seq (.clear 29) (.clear 21))))

def probeStepRoutine (colorRoutine : Code) : Code :=
  Routine.seq 27 (Assignment.routine (.copy 25 1) 10) <|
  Routine.seq 27 colorRoutine <|
  Routine.seq 27 (savePair.toRoutine 27) <|
  Routine.seq 27 colorRoutine (decidePair.toRoutine 27)

def PairResult (rel : Rows → Word → Word → Prop) (t : Mem) : Decision Word → Prop
  | .found x => t.reg 29 = .nil ∧ rel t.heap (t.reg 21) x
  | .pause => t.reg 29 = .nil ∧ t.reg 21 = .nil
  | .right => t.reg 29 = .scalar 1
  | .left => t.reg 29 = .scalar 0

def Holds (s t : Mem) := t.heap = s.heap ∧
  ∀ j : Fin 32, j = 0 ∨ (24 ≤ j.val ∧ j.val ≠ 29) → t.reg j = s.reg j

theorem Holds.rep {s t : Mem} (same : Holds s t) {xs p h f} (a : OpenTreeRep s xs p h f) :
    OpenTreeRep t xs p h f := by
  obtain ⟨heap,r⟩ := same
  exact ⟨by rw [r 0 (by decide)];exact a.shape,heap.trans a.heap,a.disj,
    (r 24 (by decide)).trans a.left,(r 25 (by decide)).trans a.right,
    (r 26 (by decide)).trans a.count,(r 27 (by decide)).trans a.null,(r 28 (by decide)).trans a.unit⟩

variable {rel : Rows → Word → Word → Prop}

private theorem pairDecision {s : Mem} {x y : Word} {test : Word → Bool × Bool}
    (a : rel s.heap (s.reg 25) x) (b : rel s.heap (s.reg 1) y)
    (nil : s.reg 27 = .nil)
    (r : s.reg 22 = bitWord (test x).1) (l : s.reg 23 = bitWord (test x).2)
    (u : s.reg 2 = bitWord (test y).1) (v : s.reg 3 = bitWord (test y).2) :
    ∃ t, (decidePair.toRoutine 27).Runs s t 9 s.size ∧ Holds s t ∧
      t.reg 20 = .scalar 1 ∧ PairResult rel t (testPair test (x,y)) := by
  have finish (tag out : Word)
      (ex : decidePair.exec s = some (((s.put 20 (.scalar 1)).put 29 tag).put 21 out))
      (ok : PairResult rel (((s.put 20 (.scalar 1)).put 29 tag).put 21 out) (testPair test (x,y))) :
      ∃ t, (decidePair.toRoutine 27).Runs s t 9 s.size ∧ Holds s t ∧
        t.reg 20 = .scalar 1 ∧ PairResult rel t (testPair test (x,y)) := by
    refine ⟨_,(Step.sound _ _ ex).1,⟨rfl,?_⟩,by simp +decide [Store.put],ok⟩
    intro j hj
    simp [Store.put,Function.update_of_ne (show j ≠ 21 by omega),
      Function.update_of_ne (show j ≠ 29 by omega),Function.update_of_ne (show j ≠ 20 by omega)]
  generalize ex : test x = X at *
  generalize ey : test y = Y at *
  rcases X with ⟨_|_,_|_⟩ <;> rcases Y with ⟨_|_,_|_⟩ <;>
    simp [bitWord] at r l u v <;>
    first
    | apply finish .nil (s.reg 25)
      · simp +decide [decidePair,Step.exec,Store.put,nil,r,l,u,v]
      · simp +decide [testPair,ex,PairResult,Store.put,a]
    | apply finish .nil (s.reg 1)
      · simp +decide [decidePair,Step.exec,Store.put,nil,r,l,u,v]
      · simp +decide [testPair,ex,ey,PairResult,Store.put,b]
    | apply finish .nil .nil
      · simp +decide [decidePair,Step.exec,Store.put,nil,r,l,u,v]
      · simp +decide [testPair,ex,ey,PairResult,Store.put]
    | apply finish (.scalar 0) .nil
      · simp +decide [decidePair,Step.exec,Store.put,nil,r,l,u,v]
      · simp +decide [testPair,ex,ey,PairResult,Store.put]
    | apply finish (.scalar 1) .nil
      · simp +decide [decidePair,Step.exec,Store.put,nil,r,u,v]
      · simp +decide [testPair,ex,ey,PairResult,Store.put]

theorem probeStepRoutine_runs {s : Mem} {x y : Word} {test : Word → Bool × Bool}
    {colorRoutine : Code} {cost : ℕ} (color : ReadsColor rel colorRoutine test cost)
    (a : rel s.heap (s.reg 25) x) (b : rel s.heap (other s) y)
    (nil : s.reg 27 = .nil) :
    ∃ t, (probeStepRoutine colorRoutine).Runs s t (2*cost+20) s.size ∧ Holds s t ∧
      t.reg 20 = .scalar 1 ∧ PairResult rel t (testPair test (x,y)) := by
  let u := s.put 1 (s.reg 25)
  have cp : (Assignment.routine (.copy 25 1) 10).Runs s u 1 s.size := Assignment.runs rfl
  obtain ⟨v,ca,ha,ra,ba,ka⟩ := color u x (by simpa [u,Store.put] using a)
  have kn : v.reg 27 = .nil := by rw [ka 27 (by decide)];simp +decide [u,Store.put,nil]
  let z := ((v.put 22 (v.reg 2)).put 23 (v.reg 3)).put 1 (other s)
  have save : (savePair.toRoutine 27).Runs v z 6 v.size := by
    refine (Step.sound _ _ ?_).1
    simp +decide [savePair,Step.seqList,Step.exec,Store.put,kn,ka 31 (by decide),
      ka 30 (by decide),u,z,other]
    split <;> rfl
  have hz : z.heap = s.heap := ha
  obtain ⟨w,cb,hb,rb,bb,kb⟩ := color z y (by rw [hz];simpa [z,Store.put] using b)
  have hw := hb.trans hz
  have keep (j : Fin 32) (ok : j = 0 ∨ 24 ≤ j.val) : w.reg j = s.reg j := by
    rw [kb j (by omega)]
    simp [z,u,Store.put,Function.update_of_ne (show j ≠ 1 by omega),
      Function.update_of_ne (show j ≠ 22 by omega),Function.update_of_ne (show j ≠ 23 by omega),
      ka j (by omega)]
  obtain ⟨t,dec,same,tag,res⟩ := pairDecision (rel:=rel) (s:=w) (x:=x) (y:=y) (test:=test)
    (by rw [hw,keep 25 (by decide)];exact a)
    (by rw [hw,kb 1 (by decide)];simpa [z,Store.put] using b)
    ((keep 27 (by decide)).trans nil)
    (by rw [kb 22 (by decide)];simp +decide [z,Store.put,ra])
    (by rw [kb 23 (by decide)];simp +decide [z,Store.put,ba]) rb bb
  have run := Routine.seq_runs 27 cp (Routine.seq_runs 27 ca
    (Routine.seq_runs 27 save (Routine.seq_runs 27 cb dec)))
  refine ⟨t,run.mono (by omega) ?_,⟨same.1.trans hw,fun j hj =>
    (same.2 j hj).trans (keep j (by omega))⟩,tag,res⟩
  have hv : v.heap = s.heap := ha
  simp [Store.size,hw,hz,hv,u,Store.put]

end DCH.Unified.Merger.Splitter
