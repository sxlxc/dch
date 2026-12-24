module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardSweep
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
import Mathlib.Tactic

/-! Live references, splitter representations, and retained guard colors for the enlarged sweep. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open TieBookWrapper (Heap Name)
open scoped Classical
open Start TwoPhaseEngine Refine DisjointCoreTwoPhase DisjointCoreCreate
open Start.Launch (edited oldInner)
open GuardWindowBridge.Schedule (Event)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out} {τ : Params}
  {ss ts ys : List SiteData} {g : Heap}

namespace Block

structure ExtendedRows (job : Work root I J K G u b flip p xs h f src out)
    (sta rows : List SiteData) : Prop where
  initial : References job.data (!b) sta
  changed : References job.data b rows
  sound : ∀ z ∈ sta ++ rows, Indexing.Sound z
  safe : ∀ᶠ τ in levels, (∀ z ∈ sta, GuardLift.Locked τ (oldInner job τ) z) ∧
    ∀ z ∈ rows, GuardLift.Locked τ (edited job τ) z

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
