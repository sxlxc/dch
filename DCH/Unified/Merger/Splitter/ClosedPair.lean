module
public import DCH.Unified.Merger.Splitter.ClosedOracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

def tag : Action → Word
  | .left => .scalar 0
  | .right => .scalar 1
  | _ => .nil

def chosen (row : ℕ → Word) : Action → Word
  | .found i => row i
  | _ => .nil

def rank : Action → Word
  | .found i => num i
  | _ => .nil

def terminal (x y : Fin 32) : Micro := .seqList [.clear 29,.copy x 21,.copy y 15]
def turn (flag : Micro) : Micro := .seqList [flag,.clear 21,.clear 15]

def decideOp : Micro :=
  .ifEq 22 27
    (.ifEq 23 27 (terminal 16 18)
      (.ifEq 2 27 (.ifEq 3 27 (terminal 17 19) (turn (.const 0 29))) (turn (.const 0 29))))
    (.ifEq 3 27 (.ifEq 2 27 (terminal 17 19) (turn (.const 1 29))) (turn (.clear 29)))

def finishPair (s : Mem) (row : ℕ → Word) (a : Action) :=
  ((s.put 29 (tag a)).put 21 (chosen row a)).put 15 (rank a)

theorem decide_exec {s : Mem} {row : ℕ → Word} {j : ℕ} {read : OracleArray.Bits}
    (z : s.reg 27 = .nil) (x : s.reg 16 = row j) (y : s.reg 17 = row (j+1))
    (u : s.reg 18 = num j) (v : s.reg 19 = num (j+1))
    (a : s.reg 22 = bitWord (read j).1) (b : s.reg 23 = bitWord (read j).2)
    (c : s.reg 2 = bitWord (read (j+1)).1) (d : s.reg 3 = bitWord (read (j+1)).2) :
    decideOp.exec s = some (finishPair s row (probe read j)) := by
  generalize e : read j = A at a b
  generalize f : read (j+1) = B at c d
  rcases A with ⟨_|_,_|_⟩ <;> rcases B with ⟨_|_,_|_⟩ <;>
    simp +decide [decideOp,terminal,turn,Step.seqList,Step.exec,Store.put,finishPair,probe,
      e,f,z,a,b,c,d,x,y,u,v,bitWord,tag,chosen,rank]

def saveBits : Micro := .seqList [.copy 2 22,.copy 3 23,.copy 17 1]
def pairCode (oracle : Program) :=
  seq (liftCode (Assignment.routine (.copy 16 1) 10)) <| seq (inspectCode oracle false) <|
    seq (liftCode (saveBits.toRoutine 27)) <| seq (inspectCode oracle true)
      (liftCode (decideOp.toRoutine 27))

structure Preserved (s t : Mem) : Prop where
  heap : t.heap = s.heap
  reg : ∀ i : Fin 32, i = 0 ∨ (4 ≤ i.val ∧ i.val ≤ 13) ∨
    (24 ≤ i.val ∧ i ≠ 29) → t.reg i = s.reg i

structure Seen (s : Mem) (row : ℕ → Word) (j : ℕ) (a : Action) : Prop where
  dir : s.reg 29 = tag a
  item : s.reg 21 = chosen row a
  index : s.reg 15 = rank a
  next : s.reg 17 = row (j+1)

variable {s t : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
theorem Preserved.rep (k : Preserved s t) (o : OpenTreeRep s xs p h f) :
    OpenTreeRep t xs p h f :=
  ⟨by rw [k.reg 0 (by decide)];exact o.shape,k.heap.trans o.heap,o.disj,
    (k.reg 24 (by decide)).trans o.left,(k.reg 25 (by decide)).trans o.right,
    (k.reg 26 (by decide)).trans o.count,(k.reg 27 (by decide)).trans o.null,
    (k.reg 28 (by decide)).trans o.unit⟩

theorem Preserved.trans {u : Mem} (a : Preserved s t) (b : Preserved t u) :
    Preserved s u := ⟨b.heap.trans a.heap,fun i h => (b.reg i h).trans (a.reg i h)⟩

theorem pair_runs {j cost : ℕ} {row : ℕ → Word} {read : OracleArray.Bits} {oracle : Program}
    (z : s.reg 27 = .nil) (x : s.reg 16 = row j) (y : s.reg 17 = row (j+1))
    (u : s.reg 18 = num j) (v : s.reg 19 = num (j+1))
    (l : Inspect oracle cost s.heap (s.reg 4) (s.reg 5) false (row j) (read j))
    (r : Inspect oracle cost s.heap (s.reg 4) (s.reg 5) true (row (j+1)) (read (j+1))) :
    ∃ t, Run (pairCode oracle) s t (2*cost+27) s.size ∧ Preserved s t ∧
      Seen t row j (probe read j) := by
  let a := s.put 1 (row j)
  let b := marked a (read j)
  let c := ((b.put 22 (b.reg 2)).put 23 (b.reg 3)).put 1 (row (j+1))
  let d := marked c (read (j+1))
  have cp : (Assignment.routine (.copy 16 1) 10).Runs s a 1 s.size :=
    Assignment.runs (by simp [Assignment.eval,x,a])
  have left := inspect_runs (s:=a) l rfl (by simp +decide [a,Store.put])
    (by simp +decide [a,Store.put]) (by simp [a,Store.put]) (by simp +decide [a,Store.put,z])
  have save : (saveBits.toRoutine 27).Runs b c 5 b.size := by
    refine (Step.sound _ _ ?_).1
    simp +decide [saveBits,Step.seqList,Step.exec,c,b,marked,a,Store.put,y]
  have right := inspect_runs (s:=c) r rfl (by simp +decide [c,b,a,marked,Store.put])
    (by simp +decide [c,b,a,marked,Store.put]) (by simp [c,Store.put])
    (by simp +decide [c,b,a,marked,Store.put,z])
  have last : (decideOp.toRoutine 27).Runs d (finishPair d row (probe read j)) 9 d.size := by
    refine (Step.sound _ _ (decide_exec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
    all_goals simp +decide [d,c,b,a,marked,Store.put,z,x,y,u,v]
  refine ⟨_,((lifted cp).seq (left.seq ((lifted save).seq (right.seq (lifted last))))).mono
    (by omega) (by simp [Store.size,d,c,b,a,marked,Store.put]),⟨rfl,?_⟩,?_⟩
  · intro i hi
    simp [finishPair,d,c,b,a,marked,Store.put,Function.update_apply]
    split_ifs <;> first | rfl | omega
  · constructor <;> simp +decide [finishPair,d,c,b,a,marked,Store.put,y]

end DCH.Unified.Merger.Splitter.ClosedTree
