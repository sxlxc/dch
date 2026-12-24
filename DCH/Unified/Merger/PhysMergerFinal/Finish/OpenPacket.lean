module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenShield
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Interval
import Mathlib.Tactic

/-! The two old splitters on each side remain on the edited lane, while the packet supplies the middle interval. -/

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


def packetL (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params) (x : ℝ) :=
  (frontSource job.post).patch.fresh.filter fun v => decide ((v.eval τ).1 ≤ x)

def packetR (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params) (x : ℝ) :=
  (frontSource job.post).patch.fresh.filter fun v => decide (x ≤ (v.eval τ).1)

theorem packet_source (first : First a target elapsed τ) :
    (frontSource job.post).patch.fresh.map (Loc.eval τ) = first.pass.ctx.view.fresh ∧
    (frontSource job.post).patch.fresh ⊆ job.data.lane b ∧ (frontSource job.post).patch.fresh.length = xs.length := by
  have len := congrArg List.length (frontSource job.post).patch.newPoints
  simp only [packet,List.length_map] at len
  refine ⟨by rw [first.pass.ctx.fresh,←(frontSource job.post).patch.newPoints,List.map_map];rfl,?_,len⟩
  intro v m
  have eq : job.data.lane b = (frontSource job.post).patch.pre ++ (frontSource job.post).patch.west ::
    ((frontSource job.post).patch.fresh ++ (frontSource job.post).patch.east :: (frontSource job.post).patch.post) := (frontSource job.post).patch.cut
  rw [eq];simp [m]

theorem filtered {x : Data} {sd : Bool} {rows : List Loc}
    (chain_ : ChainAt (x.lane sd) τ S)
    (mem : rows ⊆ x.lane sd)
    (pts : rows.map (Loc.eval τ) = closedPart (UpperChain S) l' r') :
    rows.Sublist (x.lane sd) := by
  rw [closedPart,←chain_.order,List.filter_map] at pts
  rw [Reverse.Index.same_list chain_ mem (List.filter_sublist.subset) pts]
  exact List.filter_sublist

include model in
theorem old_payload {z : SiteData}
    (mem : z ∈ History.plain job.x b)
    (side : ∀ t ∈ z.inner.map (Loc.eval τ), t.1 ≤ loX ∨ hiX ≤ t.1) :
    z.inner ⊆ job.data.lane b ∧
    z.keys.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) z.inner := by
  obtain ⟨_,_,sl⟩ := job.post.slab
  obtain ⟨_,graph⟩ := (frontSource job.post).graph
  obtain ⟨inc,owner⟩ := List.mem_filter.mp mem
  have archive := Data.mem_serial.mp inc
  obtain ⟨xs,ys,eq,_⟩ := sl.logical.index.span b z archive (Option.isNone_iff_eq_none.mp owner)
  refine ⟨?_,(graph.resident b).keyOrder z archive⟩
  intro v mv
  have here : v ∈ job.x.lane b := by rw [eq];simp [mv]
  have ord := upperChain_increasing ((painted τ I K).side b).toFinset
  rw [←model.pad.legal.side_canonical b,←(model.cert.directions b).source,List.pairwise_map] at ord
  obtain ⟨l,r,past,now⟩ := job.post.model.span
  rw [past] at here ord
  rw [now]
  rcases List.mem_append.mp here with h | h
  · simp [h]
  rcases List.mem_cons.mp h with h|h
  · simp [h]
  rcases List.mem_cons.mp h with rfl|h
  · obtain ⟨head,next⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
    rcases side _ (List.mem_map_of_mem mv) with hit|hit
    · exact ((head _ List.mem_cons_self).not_ge hit).elim
    exact (((List.pairwise_cons.mp next).1 _ List.mem_cons_self).not_ge hit).elim
  exact List.mem_append_right _ h

theorem left_inputs (low : lowCell) (active : Boundary.west first.pass.ctx.w = true) :
    low.guard_.point.1 ∈ Ioo loX first.pass.ctx.view.old.1 ∧
    (∀ v ∈ low.data.second.inner.map (Loc.eval τ), v.1 ≤ loX ∨ hiX ≤ v.1) ∧
    (∀ v ∈ low.data.first.inner.map (Loc.eval τ), v.1 ≤ loX ∨ hiX ≤ v.1) := by
  obtain ⟨a,c⟩ := Boundary.on_left low.guard_ low.key active
  have edge := low.guard_.column
  rw [a,c] at edge
  refine ⟨edge,?_,?_⟩
  · intro v m
    rw [low.data.two.points] at m
    obtain ⟨h,i⟩ := List.mem_filter.mp m
    exact .inl (first.pass.ctx.fr.edit.left_target_covers first.pass.ctx.fr.left
      (mem_upperChain.mp h) ((of_decide_eq_true i).2.trans_lt edge.2))
  intro v m
  rw [low.data.one.points] at m
  exact .inl ((of_decide_eq_true (List.mem_filter.mp m).2).2.trans
    (shield_left active low.key low.data.arc))

theorem right_inputs (high : highCell) (active : Boundary.east first.pass.ctx.w = true) :
    high.guard_.point.1 ∈ Ioo first.pass.ctx.view.old.1 hiX ∧
    (∀ v ∈ high.data.first.inner.map (Loc.eval τ), v.1 ≤ loX ∨ hiX ≤ v.1) ∧
    (∀ v ∈ high.data.second.inner.map (Loc.eval τ), v.1 ≤ loX ∨ hiX ≤ v.1) := by
  obtain ⟨a,c⟩ := Boundary.on_right high.guard_ high.key active
  have edge := high.guard_.column
  rw [a,c] at edge
  refine ⟨edge,?_,?_⟩
  · intro v m
    rw [high.data.one.points] at m
    obtain ⟨h,i⟩ := List.mem_filter.mp m
    exact .inr (first.pass.ctx.fr.edit.right_target_covers first.pass.ctx.fr.right
      (mem_upperChain.mp h) (edge.1.trans_le (of_decide_eq_true i).1))
  intro v m
  rw [high.data.two.points] at m
  exact .inr ((shield_right active high.key high.data.arc).trans
    (of_decide_eq_true (List.mem_filter.mp m).2).1)

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
