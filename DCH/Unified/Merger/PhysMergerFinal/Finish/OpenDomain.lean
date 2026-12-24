module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBill
public import DCH.Unified.Merger.PhysMergerFinal.Border.Domain
import Mathlib.Tactic

/-! Every replacement lies strictly between its source tips and in a single reversed block. -/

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

theorem left_below (low : lowCell) : low.data.start.point.1 < slabLeft.1 := by
  exact ((congrArg Prod.fst low.data.fixed).trans_lt
    (low.data.anchor.order.1.trans low.data.arc.valid.2.1.1)).trans_eq
      (congrArg Prod.fst low.key)

theorem right_above (high : highCell) : slabRight.1 < high.data.stop.point.1 := by
  exact (congrArg Prod.fst high.key.symm).trans_lt
    ((high.data.arc.valid.2.1.1.trans high.data.anchor.order.1).trans_eq
      (congrArg Prod.fst high.data.fixed.symm))

theorem left_bracket (low : lowCell) :
    ∃ line ∈ low.data.second.hi.line,
      Bracket τ (oldInner job τ) line.a line.b slabLeft.1 := by
  obtain ⟨line,mem,hit⟩ := Bracket.bound (eq:=low.guard_) low.data.two.high
  rw [low.key] at hit
  exact ⟨line,mem,hit⟩

theorem right_bracket (high : highCell) :
    ∃ line ∈ high.data.first.lo.line,
      Bracket τ (oldInner job τ) line.a line.b slabRight.1 := by
  obtain ⟨line,mem,hit⟩ := Bracket.bound (eq:=high.guard_) high.data.one.low
  rw [high.key] at hit
  exact ⟨line,mem,hit⟩

theorem held_order {t : CandidateTable S} {i j : SiteEnd S T H}
    (cells : HeldSites t i j) (lt : i.point.1 < j.point.1) : i.Ordered j := by
  have mem := (cells.in_entries j).mp cells.last_end
  have ne : j ≠ i := fun eq => lt.ne (congrArg (fun z : SiteEnd S T H => z.point.1) eq.symm)
  exact (List.pairwise_cons.mp cells.sorted_entries).1 j ((List.mem_cons.mp mem).resolve_left ne)

include plan in
theorem middle_domain {z : Reverse.Block job τ newTable} (inc : z ∈ m.middle) :
    Border.Domain (edited job τ) (oldInner job τ) (job.x.family τ (!b))
      z.a.point.1 z.b.point.1 := by
  have mem : z ∈ m.window.reverse.blocks := by
    rw [plan.edge.result]
    exact List.mem_append_right _ (List.mem_append_left _ inc)
  have fr := first.pass.ctx.fr
  exact Border.domain (Finset.union_comm (oldInner job τ) (edited job τ) ▸ fr.gp) fr.dis.symm
    (fun k mk => (fr.rev k mk).shrink fr.shrink Set.Subset.rfl)
    (fun k mk => (fr.cuts k mk).shrink Set.Subset.rfl fr.shrink)
    m.window.reverse mem m.window.forward.tiling

structure Span (job : Start.Work root I J K G u b flip p xs h f src out)
    (τ : Params)
    (l r : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (c e : ℝ) : Prop where
  covered : OpenRange job τ l.point.1 r.point.1 c e
  sorted : l.Ordered r
  domain : Border.Domain (edited job τ) (oldInner job τ) (job.x.family τ (!b))
    l.point.1 r.point.1

theorem shrink_domain (h : Border.Domain S T H l' r') (left : l' ≤ c') (right : e' ≤ r') :
    Border.Domain S T H c' e' :=
  ⟨fun t i => h.span t (Icc_subset_Icc left right i),
    h.model.restrict left right,fun t i => h.above t (Ioo_subset_Ioo left right i)⟩

theorem Span.interval {p q : newTip} (span : Span job τ p q c' e')
    {vs : List Loc} (sub : vs.Sublist (job.data.lane b))
    (items : vs.map (Loc.eval τ) = closedPart (UpperChain (edited job τ)) p.point.1 q.point.1) :
    Border.Interval job.data b τ vs p q :=
  span.domain.interval le_rfl le_rfl span.sorted sub items

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
