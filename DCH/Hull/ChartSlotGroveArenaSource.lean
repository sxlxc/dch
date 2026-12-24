module

public import DCH.Merger.Machine.ScanPivotNativeSuspendCall
public import DCH.Hull.ChartSlotGrowing
import Mathlib.Tactic

/-! Instruction checks for allocation, registration, splicing and retirement of the two input rows in the arena. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine
open scoped Classical
open PointerMachine.RecordFields FingerTree.Code FingerTree.Code.Flow Merger.Physical
open JoinDelete.Physical JoinDelete.Physical.ForkPath.Borrowed
open Lift (Checked checkedBlocks straight)
namespace Prepare

open Merger.Physical.SharedHandle

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
theorem growing_source (d : Bool) : Growing (ArenaEdit.program d) := by
  have copy : Growing clone := checkedBlocks ForkPath.Borrowed.blocks (by decide)
  have register : Checked (Register.fragment d).code :=
    checkedBlocks (Register.blocks d) (by cases d <;> decide)
  have loop : Checked (Register.body d).code := by
    unfold Register.body
    apply Checked.seq
    · exact straight _ (by decide)
    · apply Checked.seq register
      exact straight _ (by decide)
  have add : Checked (Discovery.disjointProgram d).code := by
    unfold Discovery.disjointProgram
    apply Checked.seq
    · exact straight _ (by cases d <;> decide)
    · apply Checked.seq
      · exact loop.loop _ _
      · exact straight _ (by decide)
  have edit : Checked (TwoSource.spliceF d).code := by
    have sub : Checked (SourceSplice.text_ d) :=
      ((checkedBlocks SourceSplice.setup (by decide)).link
        (checkedBlocks (SourceRows.blocks d) (by cases d <;> decide)) _).link
        (checkedBlocks SourceSplice.blocks (by decide)) _
    have via : Checked (routedCode d) := (checkedBlocks (route d) (by cases d <;> decide)).link sub (SourceSplice.start d)
    exact via.link (checkedBlocks restore (by decide)) (Flow.entry restore 0)
  have finish : Checked (ArenaEdit.saveGuards d).code := straight _ (by cases d <;> decide)
  have run : Growing (ArenaEdit.edit d) := by
    change Checked (ArenaEdit.editFragment d).code
    unfold ArenaEdit.editFragment
    apply Checked.seq _ finish
    exact Checked.seq add edit
  exact copy.seq run _

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
