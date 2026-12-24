module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Stream
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.UniformOuter
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Occurrences
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Shelf
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {mid : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out}
variable {q z : Loc} {d dir : Bool} {τ : Params} {o : OwnerRec} {i j : ℕ} {x : Data}
open Set
open Launch (oldInner edited family)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
variable {div : Heap} {east : Bool} {item : Event}
  {eqn : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}
  {ask₀ : Exact.Query}

open Refinement (First RunMem active arena)
variable {a : Enclosed w mid} {target : RunMem} {n : ℕ} {s t : State}
  {events : List Event}

def sorting (first : First a target n τ) :=
  20*first.pass.events.length + 350*first.entries.length + 520

structure Taken (first : First a target n τ) (s : State)
    (events : List Event) (div : Heap) (initial : Refine.Scratch) : Prop where
  shelf : Reverse.Shelf first s events div
  origins : Ticket.Trace w τ (Refresh.Parcel.assemble first.pass.plans first.reports) events div
  serves : Ticket.Serves w events
  run : Ticket.extended.Runs (Refine.packed (active (arena target)) initial) (Refine.packed s initial)
    (20*first.pass.events.length + 350*first.entries.length + 320)
    ((active (arena target)).size + 4*first.entries.length + 4)

theorem launch (actual : Built w) (edit : PerturbedEdit I K b p xs J G flip)
    (all : ∀ᶠ τ in levels, Nonempty (First a target n τ)) {initial : Refine.Scratch}
    (journal : Cost.Recorded (Ticket.journal initial) w.x w.lo w.a.pivot w.hi) :
    ∃ s events div, Searches w events div ∧
      (∀ᶠ τ in levels, Emit.Occurrences events τ (painted τ I K) (painted τ J G)) ∧
      ∀ᶠ τ in levels, ∀ first : First a target n τ, Taken first s events div initial := by
  obtain ⟨s,events,div,served,ok⟩ := Ticket.uniform_outer all (Refinement.logQuery w) journal
  have runs : ∀ᶠ τ in levels, ∃ es bands,
      Ticket.Output w τ (active (arena target)) s es bands events div ∧
        Nonempty (Second.Repaired bands) := by
    filter_upwards [all,ok] with τ good ready
    obtain ⟨first⟩ := good
    exact ⟨_,_,(ready first).2.1,⟨(Reverse.history first).repaired⟩⟩
  obtain ⟨pick,valid⟩ := uniform actual edit runs
  refine ⟨s,_,div,valid,?_,?_⟩
  case refine_2 =>
    filter_upwards [ok] with τ ready
    exact fun first => ⟨(ready first).2.1.retarget pick,(ready first).2.2.retarget pick,served.retarget pick,(ready first).1⟩
  filter_upwards [all,Fixed.side_triples I J K G b,ok] with τ good triples ready
  obtain ⟨first⟩ := good
  exact ((ready first).2.1.retarget pick).decoded_occurrences first.ordered triples

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
