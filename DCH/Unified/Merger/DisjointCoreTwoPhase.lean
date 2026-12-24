module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SiblingSweeps
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PoppedCursors
public import DCH.Unified.Merger.DisjointCoreTwoPhase.InvertedHeader
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Inherited
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseResources
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PassOrder
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentPair
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardEmission
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalescingBudget
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpeningReopen
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardLast
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CompleteCleanup
public import DCH.Unified.Merger.DisjointCoreTwoPhase.IdlePhases
public import DCH.Unified.Merger.DisjointCoreTwoPhase.MixedRun
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Preserve
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalLimits
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TraceBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open DisjointCore PerturbCmp

theorem register_width : R_tp = 78 + predRegs polyOrient + spare := by
  change 32 + (predRegs polyOrient + 11) + (35 + spare) = _
  omega

theorem stage_rates :
    C_tp = 15 * Phase.rate + C_slice + extra_core + Fusion.joinRate + treeRate + 376 ∧
    C_tp_space = 46 := by
  refine ⟨?_,rfl⟩
  unfold C_tp Phase.pickPrice Engine.fusionPrice
  rw [show Cleanup.retired.rate = 62 from rfl]
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
