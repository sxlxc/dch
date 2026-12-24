module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPrepare
public import DCH.Unified.Merger.PhysMergerFinal.Border.Untouched
import Mathlib.Tactic

/-! The two outer cells of a moving boundary retain their candidate intervals. -/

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

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))



include model

theorem anchor_west (low : lowCell) (active : Boundary.west first.pass.ctx.w = true)
    {c : newVertex} (same : c.origin = low.shield.origin) {p₂ : newTip}
    (wide : Span job τ low.data.start p₂ c' e') (bound : c.origin.1 ≤ p₂.point.1) :
    SameSourceEnd low.data.prior low.data.start ∧
    low.data.first.lo.matches τ false low.data.start ∧
    Border.Interval job.data b τ low.data.first.inner low.data.start (.selected c) := by
  have fr := first.pass.ctx.fr
  let wing : ReverseWing _ (oldOuter job τ) (edited job τ)
      (job.lo.eval τ) (job.hi.eval τ) false := ⟨fr.edit,fr.left,fr.right⟩
  have shield := shield_left active low.key low.data.arc
  have strict : low.data.prior.point.1 < loX := low.data.anchor.order.1.trans_le shield
  have notMoved : SameSourceEnd low.data.prior low.data.start := by
    have fix := wing.same_end low.data.prior strict
    have eq : low.data.start = wing.endpoint low.data.prior strict :=
      SiteEnd.column_injective (congrArg Prod.fst (low.data.fixed.trans fix.point))
    rw [eq]
    exact fix
  have read := Border.wing_bound wing strict low.data.fixed low.data.one.low
  have sameEnd : SameSourceEnd (.selected low.shield) (.selected c) := .selected _ _ same.symm
  refine ⟨notMoved,read, Segment_of_interval wide le_rfl bound
    (notMoved.ordered sameEnd fr.shrink low.data.anchor.order)
    (west_preserved plan model low active).1.1 ?_ (first.pass.ctx.chains b)⟩
  change _ = closedPart _ low.data.start.point.1 c.origin.1
  rw [same,low.data.fixed,wing.closed_part _ _ strict.le shield]
  exact low.data.one.points

theorem anchor_east (high : highCell) (active : Boundary.east first.pass.ctx.w = true)
    {c : newVertex} (same : c.origin = high.shield.origin) {p₁ : newTip}
    (wide : Span job τ p₁ high.data.stop c' e') (bound : p₁.point.1 ≤ c.origin.1) :
    SameSourceEnd high.data.prior high.data.stop ∧
    high.data.second.hi.matches τ true high.data.stop ∧
    Border.Interval job.data b τ high.data.second.inner (.selected c) high.data.stop := by
  have fr := first.pass.ctx.fr
  let wing : ReverseWing _ (oldOuter job τ) (edited job τ)
      (job.lo.eval τ) (job.hi.eval τ) true := ⟨fr.edit,fr.left,fr.right⟩
  have shield := shield_right active high.key high.data.arc
  have strict : hiX < high.data.prior.point.1 := shield.trans_lt high.data.anchor.order.1
  have notMoved : SameSourceEnd high.data.prior high.data.stop := by
    have fix := wing.same_end high.data.prior strict
    have eq : high.data.stop = wing.endpoint high.data.prior strict :=
      SiteEnd.column_injective (congrArg Prod.fst (high.data.fixed.trans fix.point))
    rw [eq]
    exact fix
  have read := Border.wing_bound wing strict high.data.fixed high.data.two.high
  have sameEnd : SameSourceEnd (.selected high.shield) (.selected c) := .selected _ _ same.symm
  refine ⟨notMoved,read, Segment_of_interval wide bound le_rfl
    (sameEnd.ordered notMoved fr.shrink high.data.anchor.order)
    (east_preserved plan model high active).2.1 ?_ (first.pass.ctx.chains b)⟩
  change _ = closedPart _ c.origin.1 high.data.stop.point.1
  rw [same,high.data.fixed,wing.closed_part _ _ shield strict.le]
  exact high.data.two.points

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
