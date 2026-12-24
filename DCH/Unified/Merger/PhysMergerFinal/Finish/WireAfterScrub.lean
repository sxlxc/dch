module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ScrubCarrier
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Lane
import Mathlib.Tactic

/-! Preserve the event geometry, queue and physical crossing witnesses
while clearing the retirement intervals on both sides. -/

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

structure WiredBatch (low_ : Choice job false) (high_ : Choice job true)
    (y : DisjointCoreTwoPhase.State) (events : List Event) (div archive : Heap)
    (t : Store (16+16) 10) (g : Heap) (wire : WireStore) (post boxes : Heap)
    (ps : List Item) (jobs : List Job) (bg : Basis job := .original job) : Prop where
  scrub : Scrubbed low_ high_ y events div archive t g bg
  input : CrossingWire.Input (emitted events) div (wireFrame archive g f)
  run : wireCrossingsRoutine.Runs (wireStart events div archive g f)
    wire (88*(emitted events).length+1) (bg.capacity y.size t.size+5*(emitted events).length)
  after_ : CrossingWire.Output wire (emitted events) div (wireFrame archive g f) post boxes ps
  marks : ∀ z ∈ ps, Ticket.Published job div z.event z.edges
  order : CrossingWire.ItemJobs job.data ps jobs
  owners : ∀ᶠ τ in levels, ∀ z ∈ jobs, Ticket.Owner τ (painted τ J G) z
  count : (emitted events).length ≤ 2*xs.length+12

variable {bg : Basis job}

theorem WiredBatch.inc (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg) :
    SymbolicCreate.HeapSub g wire.heap := by
  intro i r rd
  have live : i ∈ g ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
  have lookup : (wireFrame archive g f).lookup i = some r := by
    rw [wireFrame,Finmap.lookup_union_right (fun m => a.scrub.after_.blocks _ m live)]
    exact TieBookWrapper.leftRead rd
  have one := (swapSplit a.after_.eventFrame).read lookup
  have inv := a.after_.inventory
  exact (swapSplit inv.split).read ((Finmap.lookup_union_right
    (fun m => inv.disjoint _ m (Finmap.mem_of_lookup_eq_some one))).trans one)

theorem WiredBatch.stored
    (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg) :
    low_.Stored wire.heap ∧ high_.Stored wire.heap :=
  ⟨a.scrub.batch.west.sub a.inc,a.scrub.batch.east.sub a.inc⟩

theorem wire_after_scrub (low_ : Choice job false) (high_ : Choice job true)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (all : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      Nonempty (Passage first s y events div initial final work)) :
    ∃ archive t g wire post boxes ps jobs,
      WiredBatch low_ high_ y events div archive t g wire post boxes ps jobs ∧
      ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
        ∃ p : Passage first s y events div initial final work,
          Split p.result.heap (CrossingWire.eventHeap (emitted events)) archive := by
  obtain ⟨archive,_,_,_,_,_,before,parts⟩ := wire_of_passage search all
  obtain ⟨t,g,ok⟩ := scrub_carrier low_ high_ actual edit before.before
  obtain ⟨τ,first,⟨p⟩⟩ := all.exists
  have after_ := ok.after_
  obtain ⟨wire,d,c,ps,run,output,marks⟩ := Ticket.wire_runs_of_lane p.taken.shelf
    after_.separate after_.boxes ok.lanes
  have shelf : ∀ᶠ τ in levels, ∃ p : First a target elapsed τ, Reverse.Shelf p s events div := by
    filter_upwards [all] with τ step
    obtain ⟨p,⟨w⟩⟩ := step
    exact ⟨p,w.taken.shelf⟩
  obtain ⟨jobs,order,owners⟩ := Ticket.published_jobs shelf (valid_events search.stream)
    search.located marks output.originals.1
  have eq : (wireStart events div archive g f).size = y.size := by
    have shape : t.heap = (wireStart events div archive g f).heap := after_.eq
    exact congrArg Finset.card ((congrArg Finmap.keys shape.symm).trans (ok.keys rfl))
  refine ⟨archive,t,g,wire,d,c,ps,jobs,⟨ok,?_,by rw [←eq];exact run,
    output,marks,order,owners,before.count⟩,parts⟩
  have dividers := (rows_disjoint_union_right.mp before.input.dividersSeparate).1
  refine ⟨after_.separate,rows_disjoint_union_right.mpr ⟨dividers,after_.boxes⟩,
    before.input.keys,before.input.unique,before.input.queue,?_⟩
  intro item m
  obtain ⟨q,good,rd,known⟩ := p.taken.shelf.supply
    (g:=job.ext) (fun _ _ rd => rd) item m
  exact ⟨q,known.move good ok.lanes,rd⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
