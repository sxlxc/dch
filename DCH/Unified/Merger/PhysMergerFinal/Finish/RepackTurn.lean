module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLoop
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackTest
import Mathlib.Tactic

/-! The physical compression test writes only when a vertex is strictly interior to a single run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack

def write : Micro := .write 2 7 7
def high : Micro := .ifEq 8 4 write (.ifEq 8 7 write .skip)
def low : Micro := .ifEq 5 4 high (.ifEq 5 7 high .skip)
def check : Micro := .ifEq 4 7 write (.ifEq 4 6 .skip low)

def act (b : Prop) (s : Mem) (i : ℕ) (row : Row) :=
  if b then {s with heap := s.heap.insert i (Function.update row 7 (.scalar 1))} else s

theorem choose (at_ : s.reg 2 = .ptr i) (rd : s.heap.lookup i = some row)
    (ready : Ready s) :
    check.exec s = some (act (test (s.reg 5) (s.reg 4) (s.reg 8)) s i row) := by
  have put : write.exec s = some (act True s i row) := by
    simp [write,Step.exec,at_,rd,ready.2,act]
  have h : high.exec s = some (act (matchesMark (s.reg 8) (s.reg 4)) s i row) := by
    by_cases a : s.reg 8 = s.reg 4
    · simp [high,Step.exec,a,put,matchesMark]
    by_cases b : s.reg 8 = .scalar 1 <;>
      simp [high,Step.exec,a,ready.2,matchesMark,b,put,act]
  have l : low.exec s = some (act
      (matchesMark (s.reg 5) (s.reg 4) ∧ matchesMark (s.reg 8) (s.reg 4)) s i row) := by
    by_cases a : s.reg 5 = s.reg 4
    · simp [low,Step.exec,h,matchesMark,a]
    by_cases b : s.reg 5 = .scalar 1
    · have neq : s.reg 5 ≠ s.reg 4 := a
      rw [low,Step.exec,ite_eq_right neq,Step.exec,ite_eq_left (b.trans ready.2.symm),h]
      rw [show matchesMark (s.reg 5) (s.reg 4) ↔ True from iff_true_intro (.inr b), true_and]
    simp [low,Step.exec,a,ready.2,matchesMark,b,act]
  by_cases one : s.reg 4 = .scalar 1
  · simp [check,Step.exec,ready.2,one,put,act,test]
  by_cases nil : s.reg 4 = .nil
  · simp [check,Step.exec,ready.1,ready.2,nil,act,test]
  simp [check,Step.exec,ready.1,ready.2,one,nil,l,test]

def tick : Micro := .seqList [.read 2 1 3,.read 2 7 4,.seq readRight check,.copy 4 5,.copy 3 2]

def stepMask (x : Data) (D : ℕ → Prop) (v : Loc) (i : ℕ) :=
  D i ∨ i = v.addr ∧ Deep x i

theorem advance (mask : Packed D h s.heap)
    (rd : h.lookup v.addr = some row) (safe : sound x D) :
    Packed (stepMask x D v) h
      (act (Deep x v.addr) s v.addr (compress D v.addr row)).heap := by
  refine ⟨fun i => ?_⟩
  by_cases same : i = v.addr
  · subst i
    by_cases hit : Deep x v.addr
    · by_cases test : D v.addr <;>
        simp [act,hit,rd,compress,stepMask,test]
    have off : ¬D v.addr := fun m => hit (safe _ m)
    simp [act,hit,mask.lookup,rd,compress,stepMask,off]
  have eq : stepMask x D v i ↔ D i := by simp [stepMask,same]
  unfold act
  split <;> simp only [Finmap.lookup_insert_of_ne _ same,mask.lookup]
  all_goals cases h.lookup i <;> simp [compress,eq]

theorem sound.step (safe : sound x D) (v : Loc) : sound x (stepMask x D v) :=
  fun i m => m.elim (safe i) And.right

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
