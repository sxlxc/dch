module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBody
import Mathlib.Tactic

/-! Relate every hit installed by the physical splice to its unique site in the two selected archives. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)


abbrev fresh (tags : Links) := prefixRows c.plan a'.ids ctx.items
  (sta q) ctx.rows b tags
abbrev newTab (tags : Links) := Indexing.mapped job (DisjointCoreCreate.Relabel.loc tags) a'.tab
abbrev lo (tags : Links) := Indexing.select c.plan.west (a'.fresh tags false)
abbrev hi (tags : Links) := Indexing.select c.plan.east (a'.fresh tags true)

structure Replayed (x : Data) (tags : Links) : Prop where
  data : Predict q c a'.ids x tags
  coverage : Old.Coverage a'.join.book (Indexing.layout x (a'.newTab tags)) x job.data.archive ctx.bg.stock
  steady : Steady (Indexing.layout x (a'.newTab tags)) a'.run.base a'.run.stage.heap
  unique : UniqueAddress (Indexing.layout x (a'.newTab tags)) x
  context : Survey (Indexing.layout x (a'.newTab tags)) (Watch c.plan f) x
    a'.run.stage.heap (a'.lo tags) (a'.hi tags)
  requests : Indexing.Source (Indexing.layout x (a'.newTab tags)) x a'.run.stage.heap
    (a'.lo tags) (a'.hi tags) (fun d => Indexing.refresh tags (ctx.bg.stock d))
  written : ∃ us vs, Finished (Indexing.layout x (a'.newTab tags)) (Watch c.plan f)
    a'.run.stage.heap (a'.lo tags) (a'.hi tags) us vs ∧
    a'.join.t.heap = siteHeap (replaces (a'.lo tags) us) (replaces (a'.hi tags) vs) a'.run.stage.heap

theorem replayed (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (_search : Bridge.Searches job events div) (fc : Predict q c a'.ids x tags) :
    a'.Replayed x tags := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  let c : Block.Records q ctx := ⟨_,_,lane,pair,w,e,wl,er,dis,win,read⟩
  have batch := ctx.batch
  have ch := q.selected.choice
  have image := a'.image
  have unique := fc.projection.unique actual edit a'.loc fc.body
  have oldSurvey := batch.survey actual edit wl er a'.prepared ch.west_ ch.east_ image
    a'.run.rebuilt a'.run.scrubbed a'.alloc fc a'.loc a'.col
  have known := a'.cover fc.projection fc.body fc.reverse a'.loc
  have survey := oldSurvey.transport (known.steady oldSurvey.pins a'.run.wash.edit)
  have src : Indexing.Source (Indexing.layout x (a'.newTab tags)) x a'.run.stage.heap
      (a'.lo tags) (a'.hi tags) (fun d => Indexing.refresh tags (ctx.bg.stock d)) := by
    apply batch.source actual edit wl er a'.run.rebuilt ch.west_ ch.east_ a'.run.scrubbed
      fc.projection (old_index job).2 fc.body fc.targets
      (fun d => refresh_targets tags (ctx.bg.stock d)) _ a'.loc a'.col known oldSurvey.pins a'.run.wash.edit
    intro d
    cases d <;> exact fc.archive _
  refine ⟨fc,known,known.steady oldSurvey.pins a'.run.wash.edit,unique,survey,src,?_⟩
  have input := survey.input src fc.bound (layout_full _ _)
  have eq : siteArgs a'.run.l a'.run.r = siteArgs (a'.lo tags) (a'.hi tags) := by
    have low : Refers c.plan.west (a'.fresh tags false) :=
      prefix_refers job c.plan a'.ids ctx.items (sta q) ctx.rows tags false ctx.bg
    have high : Refers c.plan.east (a'.fresh tags true) :=
      prefix_refers job c.plan a'.ids ctx.items (sta q) ctx.rows tags true ctx.bg
    rw [a'.run.args,hi,lo,siteArgs,siteArgs,low.input,high.input]
  obtain ⟨us,vs,done,heap⟩ := input.replay a'.run.west a'.run.east eq
  exact ⟨us,vs,done,a'.run.finalHeap.trans heap⟩

end Body

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
