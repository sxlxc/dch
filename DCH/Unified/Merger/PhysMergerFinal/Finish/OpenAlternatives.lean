module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenChoices
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRecast
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedTiles
import Mathlib.Tactic

/-! The geometric alternatives correspond to the two actual endpoint tests and to the inner scan output. -/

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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

theorem Plan.choices :
    Nonempty (Choices τ (oldInner job τ) (job.x.family τ (!b))
      (storedRows (UpperChain ((painted τ I K).side b).toFinset) rfl)
      (Reverse.table job τ) first.pass.ctx.w.faces.p.point first.pass.ctx.w.faces.q.point
      (Boundary.west first.pass.ctx.w) (Boundary.east first.pass.ctx.w)
      (Second.endpoints first.pass.ctx.toSlab (Reverse.bands first) false)
      (Second.endpoints first.pass.ctx.toSlab (Reverse.bands first) true)
      plan.wing.pre plan.wing.post d.result.op.blocks m.middle) :=
  alternatives plan.wing m.action

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
