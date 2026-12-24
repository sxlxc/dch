module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Carrier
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


def wireStart (events : List Event) (div archive ext f : Heap) :=
  wireArgs (headE (emitted events))
    (div ∪ (CrossingWire.eventHeap (emitted events) ∪ wireFrame archive ext f))

structure Wired (job : Work root I J K G u b flip p xs h f src out)
    (y : DisjointCoreTwoPhase.State) (events : List Event) (div archive : Heap)
    (wire : WireStore) (post boxes : Heap) (ps : List Item) (jobs : List Job) : Prop where
  before : Carrier y events div archive job.ext f
  input : CrossingWire.Input (emitted events) div (wireFrame archive job.ext f)
  run : wireCrossingsRoutine.Runs (wireStart events div archive job.ext f)
    wire (88*(emitted events).length+1) (y.size+5*(emitted events).length)
  after_ : CrossingWire.Output wire (emitted events) div (wireFrame archive job.ext f) post boxes ps
  marks : ∀ z ∈ ps, Ticket.Published job div z.event z.edges
  order : CrossingWire.ItemJobs job.data ps jobs
  owners : ∀ᶠ τ in levels, ∀ z ∈ jobs, Ticket.Owner τ (painted τ J G) z
  count : (emitted events).length ≤ 2*xs.length+12

theorem valid_events {g phy : Heap} {pool : Finset Point} {es : Entries}
    (a : LocalSearch.Stream g phy pool es events) :
    ∀ z ∈ events, ∃ base, Schedule.Valid base pool es z := by
  induction events with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨_,_,ok,_,_,tail⟩ := a
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok
    exact ih tail _ m

theorem wire_of_passage (search : Bridge.Searches job events div)
    (all : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      Nonempty (Passage first s y events div initial final work)) :
    ∃ archive wire post boxes ps jobs, Wired job y events div archive wire post boxes ps jobs ∧
      ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
        ∃ p : Passage first s y events div initial final work,
          Split p.result.heap (CrossingWire.eventHeap (emitted events)) archive := by
  obtain ⟨τ,first,⟨p⟩⟩ := all.exists
  obtain ⟨g,before,sp⟩ := carrier p
  obtain ⟨t,d,c,ps,run,output,marks⟩ := Ticket.wire_runs p.taken.shelf
    before.separate before.boxes before.inc
  have existsShelf : ∀ᶠ τ in levels, ∃ p : First a target elapsed τ,
      Reverse.Shelf p s events div := by
    filter_upwards [all] with τ step
    obtain ⟨p,⟨w⟩⟩ := step
    exact ⟨p,w.taken.shelf⟩
  obtain ⟨jobs,order,owners⟩ := Ticket.published_jobs existsShelf (valid_events search.stream)
    search.located marks output.originals.1
  have eq : y.size = (wireStart events div g job.ext f).size :=
    congrArg (fun h : Heap => h.keys.card) before.eq
  refine ⟨g,t,d,c,ps,jobs,⟨before,p.taken.shelf.wire_input before.separate before.boxes before.inc,
    by rw [eq];exact run,output,marks,order,owners,p.result.published.schedule.small⟩,?_⟩
  filter_upwards [all] with σ step
  obtain ⟨q,⟨w⟩⟩ := step
  have same : w.result.heap = p.result.heap := by
    have x := swapSplit w.result.published.split
    have z := swapSplit p.result.published.split
    apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ div ∪ (job.ext ∪ f)
    · rw [Finmap.lookup_eq_none.mpr (x.sep _ m),Finmap.lookup_eq_none.mpr (z.sep _ m)]
    have r := x.eq.symm.trans z.eq
    simpa only [Finmap.lookup_union_right m] using congrArg (fun h : Heap => h.lookup i) r
  exact ⟨q,w,by rw [same];exact sp⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
