module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDomain
import Mathlib.Tactic

/-! Recover order, domain validity and budget for either wing and for the joined streak. -/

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

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

include model fixed

theorem Plan.left_span (low : lowCell) (e : newEq)
    (cells : HeldSites newTable low.data.start (.equality e))
    (inc : low.piece e cells ∈ m.middle) (eq : endpoint false = some e.point) :
    Span job τ low.data.start (.equality e) slabLeft.1 e.point.1 := by
  have lo := center_left (first:=first) (v:=e.point) (by rw [eq];rfl)
  have lt := (left_below plan low).trans_le lo.1.1
  exact ⟨plan.left_range model fixed low eq,held_order cells lt,
    shrink_domain (middle_domain plan inc) low.data.ext.order le_rfl⟩

theorem Plan.right_span (high : highCell) (e : newEq)
    (cells : HeldSites newTable (.equality e) high.data.stop)
    (inc : high.piece e cells ∈ m.middle) (eq : endpoint true = some e.point) :
    Span job τ (.equality e) high.data.stop e.point.1 slabRight.1 := by
  have hi := center_right (first:=first) (v:=e.point) (by rw [eq];rfl)
  have lt := hi.1.2.trans_lt (right_above plan high)
  exact ⟨plan.right_range model fixed high eq,held_order cells lt,
    shrink_domain (middle_domain plan inc) le_rfl high.data.ext.order⟩

theorem Plan.joined_span (low : lowCell) (high : highCell)
    (cells : HeldSites newTable low.data.start high.data.stop)
    (inc : low.bridge high cells ∈ m.middle) (eq : endpoint false = none) :
    Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1 := by
  have lt := ((left_below plan low).trans first.pass.ctx.fr.width).trans (right_above plan high)
  exact ⟨plan.joined_range model fixed low high eq,held_order cells lt,
    shrink_domain (middle_domain plan inc) low.data.ext.order high.data.ext.order⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
