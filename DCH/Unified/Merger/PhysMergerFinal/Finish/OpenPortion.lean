module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPacket
import Mathlib.Tactic

/-! Determine the exact splitter candidates for either one-sided extension and for a joined interior. -/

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


def Preserved (job : Start.Work root I J K G u b flip p xs h f src out) (z : SiteData) :=
  z.inner ⊆ job.data.lane b ∧
    z.keys.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) z.inner

include model
theorem west_preserved (low : lowCell) (active : Boundary.west first.pass.ctx.w = true) :
    Preserved job low.data.first ∧ Preserved job low.data.second := by
  obtain ⟨_,h,g⟩ := left_inputs plan low active
  exact ⟨old_payload model (plan.inside.1 (by simp only [low.data.source];simp)) g,
    old_payload model (plan.inside.1 (by simp only [low.data.source];simp)) h⟩

theorem east_preserved (high : highCell) (active : Boundary.east first.pass.ctx.w = true) :
    Preserved job high.data.first ∧ Preserved job high.data.second := by
  obtain ⟨_,h,g⟩ := right_inputs plan high active
  exact ⟨old_payload model (plan.inside.2 (by simp only [high.data.source];simp)) h,
    old_payload model (plan.inside.2 (by simp only [high.data.source];simp)) g⟩

omit model in
theorem Segment_of_interval {rows : List Loc} {l r : newTip}
    (wide : Span job τ l r c' e') {a b' : newTip}
    (lo : l.point.1 ≤ a.point.1) (hi : b'.point.1 ≤ r.point.1)
    (sorted : a.Ordered b')
    (mem : rows ⊆ job.data.lane b)
    (items : rows.map (Loc.eval τ) = closedPart (UpperChain (edited job τ)) a.point.1 b'.point.1)
    (chain_ : ChainAt (job.data.lane b) τ (edited job τ)) :
    Border.Interval job.data b τ rows a b' :=
  wide.domain.interval lo hi sorted (filtered chain_ mem items) items

theorem portion_west (low : lowCell) (active : Boundary.west first.pass.ctx.w = true)
    (e : newEq) (current : e.point.1 ∈ Ioo loX hiX)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1)
    {c : newVertex} (same : c.origin = low.shield.origin) :
    Border.Interval job.data b τ (low.data.second.inner ++ packetL job τ e.point.1)
      (.selected c) (.equality e) := by
  have fr := first.pass.ctx.fr
  have before := shield_left active low.key low.data.arc
  have prior := (left_inputs plan low active).1
  have chain_ : ChainAt (job.data.lane b) τ (edited job τ) := first.pass.ctx.chains b
  refine Segment_of_interval wide ?_ le_rfl ?_ ?_ ?_ chain_
  · exact ((congrArg Prod.fst low.data.fixed).trans_lt
      (low.data.anchor.order.1.trans_eq (congrArg Prod.fst same.symm))).le
  · exact ⟨(congrArg Prod.fst same).trans_lt (before.trans_lt current.1),trivial⟩
  · exact List.append_subset.mpr ⟨(west_preserved plan model low active).2.1,
      (fun _ m => (packet_source first).2.1 (List.mem_filter.mp m).1)⟩
  change _ = closedPart _ c.origin.1 e.point.1
  have edge : low.data.second.inner.map (Loc.eval τ) =
      closedPart (UpperChain (oldOuter job τ)) low.shield.origin.1 low.guard_.point.1 :=
    low.data.two.points
  rw [same,List.map_append,edge,fr.edit.extend_left fr.left fr.right before prior current]
  simp only [←(packet_source first).1,List.filter_map]
  rfl

theorem portion_east (high : highCell) (active : Boundary.east first.pass.ctx.w = true)
    (e : newEq) (current : e.point.1 ∈ Ioo loX hiX)
    (wide : Span job τ (.equality e) high.data.stop e.point.1 slabRight.1)
    {c : newVertex} (same : c.origin = high.shield.origin) :
    Border.Interval job.data b τ (packetR job τ e.point.1 ++ high.data.first.inner)
      (.equality e) (.selected c) := by
  have fr := first.pass.ctx.fr
  have after := shield_right active high.key high.data.arc
  have prior := (right_inputs plan high active).1
  have chain_ : ChainAt (job.data.lane b) τ (edited job τ) := first.pass.ctx.chains b
  refine Segment_of_interval wide le_rfl ?_ ?_ ?_ ?_ chain_
  · exact ((congrArg Prod.fst same).trans_lt
      (high.data.anchor.order.1.trans_eq (congrArg Prod.fst high.data.fixed.symm))).le
  · exact ⟨((current.2.trans_le after).trans_eq (congrArg Prod.fst same.symm)),trivial⟩
  · exact List.append_subset.mpr ⟨
      (fun _ m => (packet_source first).2.1 (List.mem_filter.mp m).1),
      (east_preserved plan model high active).1.1⟩
  change _ = closedPart _ e.point.1 c.origin.1
  have edge : high.data.first.inner.map (Loc.eval τ) =
      closedPart (UpperChain (oldOuter job τ)) high.guard_.point.1 high.shield.origin.1 :=
    high.data.one.points
  rw [same,List.map_append,edge,fr.edit.extend_right fr.left fr.right after prior current]
  simp only [←(packet_source first).1,List.filter_map]
  rfl

theorem portion_joined (low : lowCell) (west : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east : Boundary.east first.pass.ctx.w = true)
    (wide : Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1)
    {c t : newVertex} (l : c.origin = low.shield.origin) (r : t.origin = high.shield.origin)
    (ex : c.right = low.shield.right) (ey : t.left = high.shield.left) :
    Border.Interval job.data b τ
      (low.data.second.inner ++ (frontSource job.post).patch.fresh ++ high.data.first.inner)
      (.selected c) (.selected t) := by
  have fr := first.pass.ctx.fr
  have before := shield_left west low.key low.data.arc
  have after := shield_right east high.key high.data.arc
  have low_ := (left_inputs plan low west).1
  have high_ := (right_inputs plan high east).1
  have chain_ : ChainAt (job.data.lane b) τ (edited job τ) := first.pass.ctx.chains b
  refine Segment_of_interval wide ?_ ?_ ?_ ?_ ?_ chain_
  · exact ((congrArg Prod.fst low.data.fixed).trans_lt
      (low.data.anchor.order.1.trans_eq (congrArg Prod.fst l.symm))).le
  · exact ((congrArg Prod.fst r).trans_lt
      (high.data.anchor.order.1.trans_eq (congrArg Prod.fst high.data.fixed.symm))).le
  · refine ⟨(congrArg Prod.fst l).trans_lt ((before.trans_lt
      (low_.1.trans (low_.2.trans (high_.1.trans (high_.2.trans_le after))))).trans_eq
        (congrArg Prod.fst r.symm)),?_⟩
    change c.right.1 < t.left.1
    rw [ex,ey]
    exact separated_by_contacts low.shield high.shield low.guard_ high.guard_
      low.data.arc.valid.2.1.1 (low_.2.trans high_.1) high.data.arc.valid.2.1.1
  · exact List.append_subset.mpr ⟨(List.append_subset.mpr ⟨(west_preserved plan model low west).2.1,
      (packet_source first).2.1⟩), (east_preserved plan model high east).1.1⟩
  change _ = closedPart _ c.origin.1 t.origin.1
  have left : low.data.second.inner.map (Loc.eval τ) =
      closedPart (UpperChain (oldOuter job τ)) low.shield.origin.1 low.guard_.point.1 :=
    low.data.two.points
  have right : high.data.first.inner.map (Loc.eval τ) =
      closedPart (UpperChain (oldOuter job τ)) high.guard_.point.1 high.shield.origin.1 :=
    high.data.one.points
  rw [l,r,List.map_append,List.map_append,left,right,(packet_source first).1,
    fr.edit.join_parts fr.left fr.right _ _ _ _ before low_.1 low_.2 high_.1 high_.2 after]

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
