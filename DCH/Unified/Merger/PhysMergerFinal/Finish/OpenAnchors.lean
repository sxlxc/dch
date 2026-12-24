module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFoot
public import DCH.Unified.Merger.PhysMergerFinal.Border.RetainedCuts
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Columns
import Mathlib.Tactic

/-! Two old reverse cells have at most 32 clipped columns and at most four old marks. -/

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

theorem Plan.inside : plan.wing.pre ⊆ History.plain job.x b ∧
    plan.wing.post ⊆ History.plain job.x b := by
  have e := (split_shell plan.edge plan.position plan.wing).1
  change History.plain job.x b = _ at e
  rw [e]
  exact ⟨fun _ m => List.mem_append_left _ (List.mem_append_right _ m),
    fun _ m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))⟩

include model fixed

theorem shell_cell (first : First a target elapsed τ)
    {z : SiteData} (mem : z ∈ History.plain job.x b)
    {t : CandidateTable (oldOuter job τ)}
    {r : Exchange.Record t (oldInner job τ) (job.x.family τ (!b))}
    (row : History.Corresponds τ r z) :
    Foot priorCols job.x 1 r.lo.point.1 r.hi.point.1 ∧
      count chain r.lo.point.1 r.hi.point.1 ≤ 16 := by
  have ref := model.shape.bounds (!b)
  rw [Bool.not_not,fixed] at ref
  obtain ⟨l,h⟩ := ref _ mem _ _ row.low row.high
  have m := mem
  rw [←model.shape.streams] at m
  refine ⟨Foot.cell (List.mem_filter.mp m).1 l h,?_⟩
  have full : DisjointCore.Direction τ (painted τ I K) job.x b := first.pass.ctx.cert.directions b
  have space := full.spaced
  unfold ArchiveSpacing at space
  rw [←DisjointCoreWindow.History.plain_origins,fixed] at space
  obtain ⟨rolled,_⟩ := Border.rotated first.pass.ctx.w.pair
  rw [←l,←h]
  exact Selective.pair_columns rolled space ref mem

theorem Plan.left_anchor (e : lowCell) :
    Foot priorCols job.x 2 e.data.start.point.1 slabLeft.1 ∧
    count chain e.data.start.point.1 slabLeft.1 ≤ 32 := by
  have one := shell_cell model fixed first (plan.inside.1
    (Eq.mpr (congrArg (fun a => e.data.first ∈ a) e.data.source) (by simp) : e.data.first ∈ plan.wing.pre)) e.data.one
  have two := shell_cell model fixed first (plan.inside.1
    (Eq.mpr (congrArg (fun a => e.data.second ∈ a) e.data.source) (by simp) : e.data.second ∈ plan.wing.pre)) e.data.two
  simp only [e.data.fixed,←e.key]
  exact ⟨one.1.append two.1,(count_cut chain _ e.shield.origin.1 _).trans
    (Nat.add_le_add one.2 two.2)⟩

theorem Plan.right_anchor (e : highCell) :
    Foot priorCols job.x 2 slabRight.1 e.data.stop.point.1 ∧
    count chain slabRight.1 e.data.stop.point.1 ≤ 32 := by
  have one := shell_cell model fixed first (plan.inside.2
    (Eq.mpr (congrArg (fun a => e.data.first ∈ a) e.data.source) (by simp) : e.data.first ∈ plan.wing.post)) e.data.one
  have two := shell_cell model fixed first (plan.inside.2
    (Eq.mpr (congrArg (fun a => e.data.second ∈ a) e.data.source) (by simp) : e.data.second ∈ plan.wing.post)) e.data.two
  simp only [e.data.fixed,←e.key]
  exact ⟨one.1.append two.1,(count_cut chain _ e.shield.origin.1 _).trans
    (Nat.add_le_add one.2 two.2)⟩

theorem center_foot :
    Foot priorCols job.x 24 slabLeft.1 slabRight.1 := by
  refine ⟨job.rows.map Prod.snd,?_,?_,
    Block.old_interval first.pass.ctx.toSlab first.pass.frontRows model fixed⟩
  · rw [List.length_map,←first.pass.frontRows]
    exact first.pass.ctx.small
  obtain ⟨pre,post,cut⟩ := first.pass.ctx.contiguous
  rw [←first.pass.frontRows]
  change first.pass.ctx.toSlab.sites ⊆ spine job.x
  rw [show spine job.x = pre ++ (first.pass.ctx.toSlab.sites ++ post) from cut]
  exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
