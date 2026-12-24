module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSpans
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

variable {nodes : List SiteData} {w : SiteData}

include model fixed
theorem anchors {z : SiteData} {t : CandidateTable (oldOuter job τ)}
    {r : Exchange.Record t (oldInner job τ) (job.x.family τ (!b))}
    (m : z ∈ History.plain job.x b)
    (row : History.Corresponds τ r z) :
    z ∈ spine job.x ∧ SpineCore.Interval priorCols r.lo.point.1 r.hi.point.1 [z] := by
  have ref := model.shape.bounds (!b)
  rw [Bool.not_not,fixed] at ref
  obtain ⟨l,h⟩ := ref _ m _ _ row.low row.high
  rw [←model.shape.streams] at m
  exact ⟨(List.mem_filter.mp m).1,.step l (by rw [h];exact .done)⟩

omit model fixed in
theorem outer_mem (cut : spine job.x = nodes ++ (job.rows.map Prod.snd ++ vs)) :
    job.rows.map Prod.snd ⊆ spine job.x := by
  rw [cut]
  exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)

theorem Plan.left_source (e : lowCell) :
    (∃ pre, job.l = pre ++ [e.data.first.addr,e.data.second.addr]) ∧
    e.data.first ∈ spine job.x ∧ e.data.second ∈ spine job.x := by
  have one := anchors model fixed (plan.inside.1 (Eq.mpr
    (congrArg (fun a => e.data.first ∈ a) e.data.source)
    (by simp) : e.data.first ∈ plan.wing.pre)) e.data.one
  have two := anchors model fixed (plan.inside.1 (Eq.mpr
    (congrArg (fun a => e.data.second ∈ a) e.data.source)
    (by simp) : e.data.second ∈ plan.wing.pre)) e.data.two
  refine ⟨?_,one.1,two.1⟩
  have wing : SpineCore.Interval priorCols e.data.prior.point.1 slabLeft.1
      [e.data.first, e.data.second] := by
    simp only [←e.key]
    exact Sequence.glue one.2 two.2
  have mid := Block.old_interval first.pass.ctx.toSlab first.pass.frontRows model fixed
  obtain ⟨_,_,cut⟩ := job.post.contiguous
  have sub : [e.data.first,e.data.second] ++ job.rows.map Prod.snd ⊆ spine job.x := by
    simp [one.1,two.1,outer_mem cut]
  obtain ⟨l,r,full⟩ := (Sequence.glue wing mid).contiguous model.shape.order sub
  rw [List.append_assoc _ (job.rows.map Prod.snd),←List.append_assoc] at full
  exact ⟨_,(Boundary.names job full).1.trans (List.map_append ..)⟩

theorem Plan.right_source (e : highCell) :
    (∃ post, job.right = e.data.first.addr :: e.data.second.addr :: post) ∧
    e.data.first ∈ spine job.x ∧ e.data.second ∈ spine job.x := by
  have one := anchors model fixed (plan.inside.2 (Eq.mpr
    (congrArg (fun a => e.data.first ∈ a) e.data.source)
    (by simp) : e.data.first ∈ plan.wing.post)) e.data.one
  have two := anchors model fixed (plan.inside.2 (Eq.mpr
    (congrArg (fun a => e.data.second ∈ a) e.data.source)
    (by simp) : e.data.second ∈ plan.wing.post)) e.data.two
  refine ⟨?_,one.1,two.1⟩
  have wing : SpineCore.Interval priorCols slabRight.1 e.data.prior.point.1
      [e.data.first,e.data.second] := by
    simp only [←e.key]
    exact Sequence.glue one.2 two.2
  have mid := Block.old_interval first.pass.ctx.toSlab first.pass.frontRows model fixed
  obtain ⟨_,_,cut⟩ := job.post.contiguous
  have sub : job.rows.map Prod.snd ++ [e.data.first,e.data.second] ⊆ spine job.x := by
    simp [one.1,two.1,outer_mem cut]
  obtain ⟨l,r,full⟩ := (Sequence.glue mid wing).contiguous model.shape.order sub
  rw [List.append_assoc (job.rows.map Prod.snd)] at full
  exact ⟨_,(Boundary.names job full).2⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
