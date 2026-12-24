module

public import DCH.Merger.Machine.ScanPivotNativeSuspendDispatch
public import DCH.Hull.ChartSlotGroveArenaSource
import Mathlib.Tactic

/-! The survey, tangent walks, visible-interval publication and stable-handle handoff contain no deallocation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine
open scoped Classical
open PointerMachine.RecordFields FingerTree.Code FingerTree.Code.Flow Merger.Physical
open JoinDelete.Physical JoinDelete.Physical.ForkPath.Borrowed
open Lift (Checked checkedBlocks straight)
namespace Prepare

open Compact Merger.Physical.BridgeCode

theorem growing_narrow {a b f : ℕ} (file : Compact.File a b) {P : Routine a f}
    (h : Growing P) : Growing (Compact.narrow file P) := by
  intro pc
  change Fin P.labels at pc
  have good := h pc
  change Allowed true ((P.code pc).registers file.code)
  cases op : P.code pc <;> simp_all only [Instruction.registers,Allowed]

theorem growing_deliver : Growing deliver := by
  have alloc : Growing (Merger.Physical.BridgeCode.allocate 34) := by
    intro i;change Fin 2 at i;fin_cases i <;> trivial
  have push_ : Growing push := alloc.seq (script_effect true _ _) _
  have emit : Growing emitOne := (script_effect true _ _).seq (push_.seq (script_effect true _ _) _) _
  have collect_ : Growing collectProgram := (script_effect true _ _).seq (emit.loop _ _) _
  have sew_ : Growing sew := (script_effect true _ _).seq (((script_effect true _ _).loop _ _).seq (script_effect true _ _) _) _
  have post : Growing Compact.publish := (growing_narrow _ collect_).seq (growing_narrow _ sew_) _
  have guard_ : Growing fromGuard := (script_effect true _ _).seq ((growing_narrow _ (script_effect true _ _)).seq (script_effect true _ _) _) _
  have start : Growing beginScan := (script_effect true _ _).branch guard_ _
  have send : Growing launch := start.seq ((script_effect true _ _).seq post _) _
  have hand : Growing MergerOutput.adapter := checkedBlocks MergerOutput.blocks (by decide)
  exact send.seq hand _

theorem growing_rebuild (d : Bool) : Growing (Zig.Trim.rebuild d) := by
  have last : Growing Mark.write := growing_narrow _ (script_effect true _ _)
  have body : Growing Tangent.body := (growing_narrow _ (script_effect true _ _)).seq (script_effect true _ _) _
  have scan : Growing Tangent.walk := body.loop _ _
  have link : Growing Zig.end_ := (script_effect true _ _).seq (scan.seq ((script_effect true _ _).seq last _) _) _
  have close : Growing Zig.close := (script_effect true _ _).seq (link.seq (script_effect true _ _) _) _
  have one : Growing Zig.body := (script_effect true _ _).seq ((script_effect true _ _).branch close _) _
  have test : Growing Zig.Trim.inspect := (script_effect true _ _).seq (((script_effect true _ _).seq close _).branch one _) _
  have pass_ : Growing (Zig.Trim.run d) := (script_effect true _ _).seq ((test.loop _ _).seq (script_effect true _ _) _) _
  have restore_ : Growing (Zig.Trim.repair d) := (script_effect true _ _).seq ((script_effect true _ _).branch pass_ _) _
  exact (script_effect true _ _).seq restore_ _

theorem growing_arena : Growing Zig.Trim.arena := by
  have side (d : Bool) : Growing (Zig.Trim.arenaAlgorithm d) :=
    (growing_source d).seq ((growing_rebuild d).seq growing_deliver _) _
  exact (script_effect true _ _).seq ((side true).branch (side false) _) _

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
