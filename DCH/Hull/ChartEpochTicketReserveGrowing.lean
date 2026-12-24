module

public import DCH.Hull.ChartEpochTicketReserveStart
import Mathlib.Tactic

/-! The reservation translation never releases an address during an edit. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields head prev null blankPtr project)
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}




open RecordFields FingerTree.Code.Link

theorem growing_blank (r : Fin (R+4)) : Growing (blankPtr (R:=R) (F:=6) r) := by
  intro i
  simp only [blankPtr]
  split <;> trivial

theorem growing_issue (r : Fin R) : Growing (issue r) :=
  ((growing_blank _).branch (script_effect true _ _) _).seq (script_effect true _ _) _

theorem growing_free (r : Fin R) : Growing (free r) :=
  (script_effect true _ _).seq ((script_effect true _ _).loop _ _) _

theorem growing_program (P : Routine R 6) : Growing (program P) := by
  intro pc
  let pair := (Fintype.equivFin (Pos P)).symm pc
  change Allowed true (body P pair.1 pair.2)
  generalize pair.1=i
  generalize pair.2=l
  rcases l with _|⟨r,j|k⟩
  · cases op : P.code i <;> simp [body,dispatch,op,ordinary,RecordFields.routine,Routine.bank,
      Instruction.registers,RecordFields.fields,jump,rename,Allowed]
  · have ok := growing_issue r j
    cases op : (issue r).code j <;> simp_all [body,Allowed,jump,rename]
  · have ok := growing_free r k
    cases op : (free r).code k <;> simp_all [body,Allowed,jump,rename]

theorem growing_call (P : Routine R 6) : Growing (call P) :=
  ((growing_blank _).seq (script_effect true _ _) _).seq (growing_program P) _

end DCH.PointerMachine.Reserve
