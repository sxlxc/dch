module

public import DCH.Hull.ChartSlotTranslateGroup
public import DCH.Hull.ChartGroupNativeSearch
import Mathlib.Tactic

/-! Queue cells are retained until the release of this arena. A release
writes a self-link into field zero of a retired queue entry. That field
formerly pointed to its successor, which cleanup already saved. The
translation is used only with a proof that the rows have been retired. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine RecordFields
open FingerTree.Code.Link
open scoped Classical

variable {R F : ℕ} {P Q : Routine R (F+1)}

def markOp : Instruction (Fin R) (Fin (F+1)) L → Instruction (Fin R) (Fin (F+1)) L
  | .release r k => .write r 0 r k
  | op => op

def defer (P : Routine R (F+1)) : Routine R (F+1) := ⟨_,P.first,fun i => markOp (P.code i)⟩

theorem deferred (P : Routine R (F+1)) : Growing (defer P) := by
  intro i;change Allowed true (markOp (P.code i));cases P.code i <;> trivial

theorem defer_eq (safe : Growing P) : defer P=P := by
  suffices (fun i => markOp (P.code i))=P.code by unfold defer;rw [this]
  funext i
  have ok := safe i
  cases op : P.code i <;> first | rfl | simp [op,Allowed] at ok

theorem defer_seq (r : Fin R) (P Q : Routine R (F+1)) :
    defer (.seq r P Q)=.seq r (defer P) (defer Q) := by
  unfold defer Routine.seq
  congr 1;funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left]
    cases P.code j <;> rfl
  · simp only [Fin.addCases_right]
    cases Q.code j <;> rfl

theorem defer_bank (P : Routine R (F+1)) (n : ℕ) :
    defer (P.bank n)=(defer P).bank n := by
  unfold defer Routine.bank
  congr 1;funext i
  change markOp ((P.code i).registers (Fin.castAdd n))=(markOp (P.code i)).registers (Fin.castAdd n)
  cases P.code i <;> rfl

theorem defer_loop (P : Routine R (F+1)) (c : Comparison R) (r : Fin R) :
    defer (.repeatWhile c r P)=.repeatWhile c r (defer P) := by
  unfold defer Routine.repeatWhile
  congr 1;funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · cases c <;> rfl
  · rfl
  · simp only [Fin.cases_succ]
    cases P.code k <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
