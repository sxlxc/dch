module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBudget
import Mathlib.Tactic

/-! The old reserves and the output accounting are independent of stack order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open MergerCharges MergerReplace
open Traversal (available)
namespace EnclosedSpan

namespace OpenBudget
variable {x : Data} {old price rows time q v w m n : ℕ} {ys zs : List SiteData}


theorem shift {us vs : List SiteData}
    (b : OpenBudget first x (archiveReserve us) ys time price rows) (pr : us.Perm vs) :
    OpenBudget first x (archiveReserve vs) ys time price rows := by
  have eq : archiveReserve us = archiveReserve vs := (pr.map siteReserve).sum_eq
  rwa [← eq]

theorem reorder (b : OpenBudget first x old ys time price rows) (pr : ys.Perm zs) :
    OpenBudget first x old zs time price rows := by
  have same : Second.marked τ ys = Second.marked τ zs := by
    ext p
    simp only [Selection.marked_iff,pr.mem_iff]
  have eq : archiveReserve ys = archiveReserve zs := (pr.map siteReserve).sum_eq
  unfold OpenBudget at b ⊢
  rwa [← same, ← eq, ← pr.length_eq]

end OpenBudget
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
