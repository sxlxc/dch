module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Patched
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CleanCore
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FreePublish
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ContextPredict
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginScope
import Mathlib.Tactic

/-! Actual reconstruction and commit for two discharged cut choices, with the new owner and index addresses retained. -/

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

variable {ctx : Context q}

def Context.Expanded (ctx : Context q) : Prop :=
  ctx = Context.original q ∨
    (∃ a : Margin.Scope job, ctx.bg.ext = a.ext ∧ ctx.bg.stock = a.data.archive) ∧
    ctx.archive.keys = ((sta q ++ ctx.rows).flatMap SiteData.ids).toFinset ∧
    ArchivePath.Walk ctx.archive 0 ((sta q).map SiteData.addr).reverse ∧
    ArchivePath.Walk ctx.archive 0 (ctx.rows.map SiteData.addr).reverse

structure Body (c : Records q ctx) where
  left : c.left = q.selected.low.blank
  right : c.right = q.selected.high.blank
  prepared : Finish.Prepared c.plan
  join : Join c.plan
  run : CleanJoin job q.selected.ls q.selected.rs c.plan join
  dst : Heap
  core : Heap
  transition : Repair.Transition flip c.win.pre (Repair.memo q.selected.ls q.selected.rs)
    join.t.heap dst
  image : Indexing.PlainImage ctx.archive (sta q) ctx.rows
  cover : Indexing.Certified job (q.selected.ls 5) (q.selected.rs 5) ctx.bg join.book
  total : ∀ i ∈ job.data.both.flatMap SiteData.ids, i ∈ ctx.bg.ext →
    i ∈ (Indexing.stockRows ctx.bg).flatMap SiteData.ids
  commit : Repair.PreparedCommit join.log join.book flip c.win.pre (ctx.registers q) join.t.heap dst
  tracks : Tracks c.plan.x (installed c.plan.jumps c.plan.jobs) core
  tape : ∃ more, Split dst core more ∧ Hull.Boxes f more c.plan.jobs
  ids : List ℕ
  alloc : Alloc q c run.base ids
  tab : IncidentTable
  loc : Retiring.Located job tab
  col : Indexing.Columns job run.base tab
  origin : ctx.Expanded q

theorem Body.words {c : Records q ctx} (a' : Body q c) :
    a'.join.words = Repair.words (logWords q) := by
  unfold Join.words
  rw [←a'.commit.1,ctx.patch,regs_log,Repair.recorded,Repair.words_suppress]

theorem bodyAt (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (origin : ctx.Expanded q)
    (image : Indexing.PlainImage ctx.archive (sta q) ctx.rows)
    (cover : Indexing.Certified job (q.selected.ls 5) (q.selected.rs 5) ctx.bg ctx.book)
    (total : ∀ i ∈ job.data.both.flatMap SiteData.ids, i ∈ ctx.bg.ext →
      i ∈ (Indexing.stockRows ctx.bg).flatMap SiteData.ids)
    (search : Bridge.Searches job events div)
    (old : SpineFront.HistoricalTips job.x I K b) (saved : CutUndo.Saved job (Repair.cuts (logWords q)))
    (c : Records q ctx) (l : c.left = q.selected.low.blank) (r : c.right = q.selected.high.blank)
    (active : Cost.Patchable c.plan (Repair.words (logWords q)))
    (geom : Predictable q c) : Nonempty (Body q c) := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  change lo = _ at l
  change hi = _ at r
  subst lo hi
  let c : Records q ctx := ⟨_,_,lane,pair,w,e,wl,er,dis,win,read⟩
  have batch := ctx.batch
  have ch := q.selected.choice
  obtain ⟨⟨prep⟩,_⟩ := batch.propose actual edit pair wl er search win
  have sites := batch.setup (pair:=pair) actual edit wl er prep ch.west_ ch.east_ image
    cover (Indexing.old_index job).2 geom
  obtain ⟨join,log,journal,⟨run⟩⟩ := clean_join q actual edit c rfl rfl (prep.install_patched active) sites saved
  obtain ⟨dst,core,step,tr,tape⟩ :=
    batch.cleaned_core actual edit read pair wl er prep old ch.lo ch.hi ch.west_ ch.east_ run
  obtain ⟨ids,allocation⟩ := batch.allocated actual edit wl er run.rebuilt run.scrubbed prep
  obtain ⟨tab,loc,col⟩ := batch.columns actual edit wl er run.rebuilt run.scrubbed
  exact ⟨rfl,rfl,prep,join,run,dst,core,step,image,journal.symm ▸ cover,total,
    prepared_commit q log journal step,tr,tape,
    ids,allocation,tab,loc,col,origin⟩

theorem body (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (old : SpineFront.HistoricalTips job.x I K b) (saved : CutUndo.Saved job (Repair.cuts (logWords q)))
    (c : Records q) (l : c.left = q.selected.low.blank) (r : c.right = q.selected.high.blank)
    (active : Cost.Patchable c.plan (Repair.words (logWords q)))
    (geom : Predictable q c) : Nonempty (Body q c) := by
  exact bodyAt (ctx:=.original q) q actual edit (.inl rfl) (Indexing.plain_image edit search q.geo q.pass q.parts)
    Indexing.certified_empty (fun _ m _ => m) search old saved c l r active geom

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
