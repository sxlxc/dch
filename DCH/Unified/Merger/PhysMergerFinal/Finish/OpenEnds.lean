module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSource
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDuct
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenIntervals
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortTested
import Mathlib.Tactic

/-! Identify both old cells through the old spine address sequences in the saved register bank. -/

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
  {left right : List SiteData} {stock : Bool → List SiteData} {ll rr : Bool}
  (cut : Outlook.Expanded job stock us left right vs ll rr)
  (plan : Plan d (us ++ left) (right ++ vs) m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)


include cut

theorem Plan.old_low (a : lowCell) (onL : ll = true) : left = [a.data.first,a.data.second] := by
  have take : Outlook.side (us ++ left) b = Outlook.side us b ++ left := by
    rw [Outlook.side,List.filter_append]
    exact congrArg (_ ++ ·) (List.filter_eq_self.mpr fun _ m => beq_iff_eq.mpr (cut.west _ m))
  have eq := take.symm.trans (plan.left.trans ((congrArg (plan.edge.prefix_ ++ ·) a.data.source).trans
      (List.append_assoc ..).symm))
  refine (List.append_inj eq ?_).2
  have h := congrArg List.length eq
  simp [cut.low,onL] at h
  rw [List.length_append]
  omega

theorem Plan.old_high (a : highCell) (onR : rr = true) : right = [a.data.first,a.data.second] := by
  have take : Outlook.side (right ++ vs) b = right ++ Outlook.side vs b := by
    rw [Outlook.side,List.filter_append]
    exact congrArg (· ++ _) (List.filter_eq_self.mpr fun _ m => beq_iff_eq.mpr (cut.east _ m))
  have eq := take.symm.trans (plan.right.trans ((congrArg (· ++ plan.edge.suffix_) a.data.source).trans
      (List.append_assoc [a.data.first,a.data.second] a.data.kept plan.edge.suffix_)))
  exact (List.append_inj eq (by simp [cut.high,onR])).1

include model fixed

theorem Plan.old_left (a : lowCell) (onL : ll = true) :
    SpineCore.Interval priorCols a.data.start.point.1 slabLeft.1 left := by
  have one := anchors model fixed (plan.inside.1 (Eq.mpr
    (congrArg (fun s => a.data.first ∈ s) a.data.source)
    (by simp) : a.data.first ∈ plan.wing.pre)) a.data.one
  have two := anchors model fixed (plan.inside.1 (Eq.mpr
    (congrArg (fun s => a.data.second ∈ s) a.data.source)
    (by simp) : a.data.second ∈ plan.wing.pre)) a.data.two
  have e := plan.old_low cut a onL
  conv => rhs;rw [e]
  rw [a.data.fixed]
  simp only [←a.key]
  exact Sequence.glue one.2 two.2

theorem Plan.old_right (a : highCell) (onR : rr = true) :
    SpineCore.Interval priorCols slabRight.1 a.data.stop.point.1 right := by
  have one := anchors model fixed (plan.inside.2 (Eq.mpr
    (congrArg (fun s => a.data.first ∈ s) a.data.source)
    (by simp) : a.data.first ∈ plan.wing.post)) a.data.one
  have two := anchors model fixed (plan.inside.2 (Eq.mpr
    (congrArg (fun s => a.data.second ∈ s) a.data.source)
    (by simp) : a.data.second ∈ plan.wing.post)) a.data.two
  have e := plan.old_high cut a onR
  conv => rhs;rw [e]
  rw [a.data.fixed]
  simp only [←a.key]
  exact Sequence.glue one.2 two.2

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
