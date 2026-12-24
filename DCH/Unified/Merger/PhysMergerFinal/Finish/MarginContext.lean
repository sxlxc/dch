module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginCarrier
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginRecords
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardArchive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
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

namespace Margin
open Block Retiring
open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {r : Block.Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Scope job)
  (sp : Split sc.recorded.heap sc.ext
    (archive ∪ (div ∪ (CrossingWire.eventHeap (emitted events) ∪ f))))
  (sep : archive.Disjoint (div ∪ (CrossingWire.eventHeap (emitted events) ∪ f)))

open ArchivePath (Walk)
variable {rows pre post : List SiteData} {left right : Bool}
  (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)

/-- The archive and exterior used by publication are exactly those left by
the two boundary passes and the detachment of the old sites. -/
structure Prepared (ctx : Context q) (rows : List SiteData) (book : Indexing.Old.Journal) : Prop where
  places : ctx.bg = sc.basis actual edit q.selected.archive
  outer : ctx.base = sc.ext
  tape : ctx.book = book
  cells : ctx.rows = rows
  heap : ctx.t.heap = sc.recorded.heap
  live : ctx.archive = archive
  start : ctx.Expanded q
  valid : ctx.Valid q
  full : ∀ i ∈ job.data.both.flatMap SiteData.ids, i ∈ ctx.bg.ext →
    i ∈ (Indexing.stockRows ctx.bg).flatMap SiteData.ids
  paths : Walk ctx.archive 1 ((sta q).map SiteData.addr) ∧ Walk ctx.archive 1 (ctx.rows.map SiteData.addr)

include sp sep in
theorem prepare_context (book : Indexing.Old.Journal)
    (search : Bridge.Searches job events div)
    (sides : Outlook.Expanded job sc.data.archive pre sc.us sc.vs post left right)
    (image : Indexing.PlainImage archive (sta q) rows) (extra : ExtendedRows job (sta q) rows)
    (keys : archive.keys = ((sta q ++ rows).flatMap SiteData.ids).toFinset)
    (low : Walk archive 0 ((sta q).map SiteData.addr).reverse)
    (high : Walk archive 0 (rows.map SiteData.addr).reverse)
    (west : Walk archive 1 ((sta q).map SiteData.addr))
    (east : Walk archive 1 (rows.map SiteData.addr)) :
    ∃ ctx : Context q, Prepared q sc (archive:=archive) actual edit ctx rows book := by
  obtain ⟨wire,g,boxes,ps,jobs,batch⟩ := rebuilt q sc sp sep actual edit search
  let ctx : Context q := ⟨rows,sc.basis actual edit q.selected.archive,book,archive,
    ⟨q.selected.t.reg,sc.recorded.heap⟩,sc.ext,wire,g,boxes,ps,jobs,batch,sides.owners,
    fun z m => (image.site z m).2,extra.sound⟩
  refine ⟨ctx,rfl,rfl,rfl,rfl,rfl,rfl,.inr ⟨⟨sc,rfl,rfl⟩,keys,low,high⟩,
    ⟨image,extra⟩,?_,west,east⟩
  exact fun _ m live => sc.restore_keys m live

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
