module

public import DCH.Hull.ChartSlotJoin
public import DCH.Hull.ChartSlotCheck
import Mathlib.Tactic

/-! A two-level physical join with charged permanent down-links, ready for the same packed compiler as the group queue. Its peak space is unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open RecordFields

theorem growing_bind (side : Bool) : Growing (bind side) :=
  (script_effect true _ _).seq (((script_effect true _ _).loop _ _).seq (script_effect true _ _) _) _

theorem growing_walk : Growing walk := by
  have branch : Growing (Routine.branch testSide (bind true) (bind false)) :=
    (growing_bind true).branch (growing_bind false) _
  have body : Growing turn := (script_effect true _ _).seq branch _
  exact body.loop _ _

theorem growing_program (port : Fin 16) : Growing (program port) :=
  (script_effect true _ _).seq growing_walk _

theorem growing_two : Growing twoLevels :=
  Lift.checked_join.seq ((growing_program 12).seq (growing_program 13) 0) 0

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
