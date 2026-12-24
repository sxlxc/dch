module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutBatch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Wired
import Mathlib.Tactic

/-! Run the scrub routine directly on the heap of the two-phase
engine, with the divider, archive, event, and outer heaps framed. -/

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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

structure Scrubbed (low_ : Choice job false) (high_ : Choice job true)
    (y : DisjointCoreTwoPhase.State) (events : List Event) (div archive : Heap)
    (t : Store (16+16) 10) (g : Heap)
    (bg : Basis job := .original job) : Prop where
  before : Carrier y events div (bg.prior.getD archive) job.ext f
  run : bg.prior = none → scrubBoth.Runs (Banks.store low_.fingers high_.fingers y.heap) t
    (scrubWork low_ high_) y.size
  batch : Batch low_ high_ g bg
  after_ : Carrier ⟨y.reg,t.heap⟩ events div archive g f
  keys : bg.prior = none → t.heap.keys = y.heap.keys

theorem scrub_carrier (low_ : Choice job false) (high_ : Choice job true)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (base : Carrier y events div archive job.ext f) :
    ∃ t g, Scrubbed low_ high_ y events div archive t g := by
  let top := div ∪ (CrossingWire.eventHeap (emitted events) ∪ archive)
  have split : Split y.heap top (job.ext ∪ f) := by
    refine ⟨by simp only [top,base.eq,wireFrame,Finmap.union_assoc],
      rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp base.boxes).2,
        rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp base.separate).2,base.blocks⟩⟩⟩
  obtain ⟨t,g,go,part,result⟩ := scrubBoth_runs low_ high_ actual edit
    (split.swap job.post.disjoint).1
  have carrier : Split t.heap top (g ∪ f) :=
    (part.swap (rows_disjoint_union_right.mp split.sep).2).1
  have keys : t.heap.keys = y.heap.keys := by
    rw [carrier.eq,split.eq]; simp only [Finmap.keys_union,(show g.keys = job.ext.keys from result.keys)]
  have more : (g ∪ f).keys = (job.ext ∪ f).keys := by simp only [Finmap.keys_union,(show g.keys = job.ext.keys from result.keys)]
  have frame : (wireFrame archive g f).keys = (wireFrame archive job.ext f).keys := by
    simp only [wireFrame,Finmap.keys_union,(show g.keys = job.ext.keys from result.keys)]
  exact ⟨_,_,base,fun _ => go,result,⟨by simp only [carrier.eq,top,wireFrame,Finmap.union_assoc],
    (TieBookWrapper.sepKeys frame base.separate.symm).symm,
    (TieBookWrapper.sepKeys frame base.boxes.symm).symm,
    (TieBookWrapper.sepKeys more base.blocks.symm).symm,base.head,base.nil⟩,fun _ => keys⟩

theorem Scrubbed.lanes {bg : Basis job} (ok : Scrubbed low_ high_ y events div archive u' g bg) :
    ∀ d, Visible job d (wireFrame archive g f) := by
  have inc : SymbolicCreate.HeapSub g (wireFrame archive g f) := by
    intro i r rd
    have live : i ∈ g ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
    rw [wireFrame,Finmap.lookup_union_right (fun m => ok.after_.blocks _ m live)]
    exact TieBookWrapper.leftRead rd
  intro d
  cases d
  · exact (ok.batch.west.sub inc).view.lane
  exact (ok.batch.east.sub inc).view.lane

end DCH.Unified.Merger.PhysMergerFinal.Finish
