module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Reach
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

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {ls rs : Tip.Register} {west : Choice job false} {east : Choice job true}

theorem occurrence (all : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      Nonempty (Passage first s y events div initial final work)) :
    ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G) := by
  filter_upwards [all,Fixed.side_triples I J K G b] with τ data triples
  obtain ⟨first,⟨p⟩⟩ := data
  exact p.taken.shelf.decoded_occurrences first.ordered triples

def after (N : ℕ) (b : Bool) := Routine.seq (Finish.arg (Reserve (area N)) 19)
  (Ends.program (scratchWidth+N)) (code N b)

def runCost (b : Bool) (g : Fin 3 → List ℕ) :=
  Ends.price + Ends.steps g + 1 + cost b

def atEnd (r : Frame N) (y : DisjointCoreTwoPhase.State) (e : Refine.Scratch)
    (g : Fin 3 → List ℕ) : Frame N := Ends.updated r y e g

structure Routed (r : Frame N) (y : DisjointCoreTwoPhase.State) (events : List Event)
    (div : Heap) (initial final : Refine.Scratch) (s : DisjointCoreTwoPhase.State)
    (a : Enclosed job mid) (elapsed work : ℕ) where
  atLevel : Params
  picked : First a (middle r) elapsed atLevel
  pass : Passage picked s y events div initial final work
  selected : Result job y events div a (middle r) elapsed s initial final work

namespace Routed
variable {r : Frame N}

def output (q : Routed r y events div initial final s a elapsed work) :=
  q.selected.output (atEnd r y final (feeds q.pass))

def time (q : Routed r y events div initial final s a elapsed work) :=
  runCost b (feeds q.pass)

theorem size (q : Routed r y events div initial final s a elapsed work) :
    q.output.size = y.size := congrArg Finset.card (q.selected.batch.scrub.keys rfl)

end Routed

theorem after_runs {r : Frame N}
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (search : Bridge.Searches job events div)
    (all : ∀ᶠ τ in levels, ∃ first : First a (middle r) elapsed τ,
      Nonempty (Passage first s y events div initial final work)) :
    ∃ q : Routed r y events div initial final s a elapsed work,
      (after N b).Runs (returnFrom r y final) q.output q.time y.size := by
  obtain ⟨τ,x,⟨p⟩⟩ := all.exists
  have go := Ends.program_runs edit search (occurrence all) p r
  obtain ⟨next,run⟩ := code_runs (atEnd r y final (feeds p)) (stable x y final (feeds p))
    rfl actual edit old search all
  let q : Routed r y events div initial final s a elapsed work := ⟨τ,x,p,next⟩
  exact ⟨q,(Routine.seq_runs (Finish.arg (Reserve (area N)) 19) go run).mono le_rfl
    (max_le le_rfl le_rfl)⟩
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
