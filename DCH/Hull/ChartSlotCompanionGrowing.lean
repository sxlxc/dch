module

public import DCH.Hull.ChartSlotCompanionTrace
import Mathlib.Tactic

/-! The two-level translation produces only growing code. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open RecordFields FingerTree.Code.Link

theorem growing_allocate (j : Scratch R) : Growing (allocate j) := by
  intro pc
  simp only [allocate]
  split <;> trivial

theorem growing_prepare (p : Fin R) : Growing (prepare p) :=
  (script_effect true _ _).seq ((script_effect true _ _).branch
    ((growing_allocate _).seq (script_effect true _ _) _) _) _

theorem growing_atom (a : Atom (R+6) 9) : Growing a.code :=
  script_effect true (.atom a) (head R)

theorem growing_action (q : Job R) : Growing (action q) := by
  unfold action read write
  split_ifs
  all_goals first | exact growing_atom _ | exact (growing_prepare _).seq (growing_atom _) _

theorem growing_program (P : Native R) : Growing (program P) := by
  intro pc
  let pair := (Fintype.equivFin (Pos P)).symm pc
  change Allowed true (body P pair.1 pair.2)
  generalize pair.1=i
  generalize pair.2=l
  rcases l with _|⟨q,j⟩
  · cases op : P.code i <;> simp [body,dispatch,op,enter,jump,Allowed]
  · have ok := growing_action q j
    cases op : (action q).code j <;> simp_all [body,Allowed,jump,rename]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
