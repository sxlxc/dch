module

public import DCH.Hull.ChartSlotGrowing
import Mathlib.Tactic

/-! Every instruction in the two merger creations is covered by
the packed growing-code simulation, including empty-input paths. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine RecordFields FingerTree.Code FingerTree.Code.Flow Merger.Physical
open JoinDelete.Physical SharedHandle SharedHandle.Creation
open scoped Classical

theorem checked_header (d : Bool) : Checked (header d).code :=
  ((checkedBlocks SourceHeader.setupCode (by decide)).link
    (checkedBlocks (SourceRows.blocks d) (by cases d <;> decide)) _).link
    (checkedBlocks SourceHeader.finish_ (by decide)) _

theorem checked_setup : Checked SharedHandle.Creation.setup.code := by
  unfold SharedHandle.Creation.setup saveRight switchSide
  apply Checked.seq
  · apply Checked.seq
    · apply Checked.seq
      · apply Checked.seq
        · exact straight _ (by decide)
        · exact checked_header false
      · exact straight _ (by decide)
    · exact checked_header true
  · exact straight _ (by decide)

theorem checked_prepare : Checked prepare.code := by
  unfold prepare
  apply Checked.seq checked_setup
  exact checkedBlocks Alignment.blocks (by decide)

theorem checked_refresh : Checked HullRefresh.text_ := by
  have merge : Checked UnionScan.text_ := (checkedBlocks MergeMachine.blocks (by decide)).link
    (checkedBlocks ScanMachine.blocks (by decide)) (Flow.entry ScanMachine.blocks 0)
  exact (((checkedBlocks HullRefresh.fetchSources (by decide)).link merge HullRefresh.beginScan).link
    (checkedBlocks ReverseMachine.blocks (by decide)) (Flow.entry ReverseMachine.blocks 0)).link
    (checkedBlocks VisibleFlags.blocks (by decide)) (Flow.entry VisibleFlags.blocks 0)

theorem checked_finish : Checked finishCode :=
  (checkedBlocks gate (by decide)).switch
    ((show Checked nilCode from fun _ => trivial).either checked_refresh) lastChoice

set_option maxRecDepth 8192 in
theorem checked_create : Growing ExtractorMove.create :=
  (checked_prepare.switch checked_finish (fun _ => finishStart)).link
    (checkedBlocks MergerOutput.blocks (by decide)) (Flow.entry MergerOutput.blocks 0)

theorem checked_packet : Growing PacketCopy.program := checkedBlocks PacketCopy.blocks (by decide)

theorem checked_source : Growing JoinFork.create := by
  have args := script_effect true JoinFork.arguments 0
  have move := script_effect true ExtractorSources.rightArgs 0
  have pair := script_effect true ExtractorSources.pair 0
  have copy := checked_packet.bank 6
  exact (args.seq (copy.seq (move.seq (copy.seq pair 0) 0) 0) 0).seq (checked_create.bank 6) 0

theorem checked_walk : Growing JoinLevel.back := by
  have good : Checked JoinLevel.one.code := straight _ (by decide)
  exact Checked.loop (p:=JoinLevel.one) good 2 3

theorem checked_alloc : Growing JoinLevel.alloc := by
  intro pc;simp only [JoinLevel.alloc];split <;> trivial

theorem checked_level : Growing JoinLevel.program :=
  (script_effect true JoinLevel.init 0).seq
    ((checked_walk.bank 6).seq (checked_alloc.seq (script_effect true JoinLevel.fields 0) 0) 0) 0

theorem checked_leaf : Growing JoinFork.leafProgram :=
  (script_effect true JoinFork.saveChild 0).seq
    (checked_alloc.seq (script_effect true JoinFork.startLeaf 0) 0) 0

theorem checked_join : Growing JoinFork.twoLevels := by
  have fork : Growing JoinFork.program := checked_source.seq checked_level 0
  exact fork.seq (checked_leaf.seq fork 0) 0

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
