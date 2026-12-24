module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Launch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Heads
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SecondPeak
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Access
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
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

def second (b : Bool) : Refine.Code := .seq (Refine.main (port 27))
    Ticket.extended (Heads.program b)

structure Passage (first : First a target elapsed τ) (s y : DisjointCoreTwoPhase.State)
    (events : List Event) (div : Heap) (initial final : Refine.Scratch) (work : ℕ) where
  taken : Taken first s events div initial
  n : ℕ
  extra : Refine.Scratch
  result : Normal.Completed first s y events div J.points initial extra n
  hands : final = Heads.recorded result.t extra
  price : work ≤ sorting first + 1 + (n+6)

theorem second_at (edit : PerturbedEdit I K b p xs J G flip)
    (first : First a target elapsed τ)
    (take : Taken first s events div initial) (ok : Reverse.Marked.Access job τ)
    (stream : Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (C : ℕ)
    (bound : target.size ≤ peak 0 * (volume I + xs.length) + f.keys.card) :
    ∃ k y e, (second b).Runs (Refine.packed (active (arena target)) initial)
      (Refine.packed y e) k (ceiling C*(volume I+xs.length)+f.keys.card) ∧
      Nonempty (Passage first s y events div initial e (200+k)) := by
  obtain ⟨y,e,n,_,⟨pub⟩⟩ := Normal.finish_runs edit ok first take.shelf stream.stream geo initial
  have go := Heads.recorded_runs pub
  have eq : (Reverse.bands first).length = first.entries.length := by
    simpa [Reverse.bands] using first.ordered.fit.length_eq
  rw [eq] at go
  have call := take.run
  have mid : s.size ≤ target.size + 4*first.entries.length + 4 := take.run.output_size
  refine ⟨_,y,Heads.recorded pub.t e,(Routine.seq_runs (Refine.main (port 27)) call go).mono le_rfl ?_,
    ⟨take,n,e,pub,rfl,by unfold sorting;omega⟩⟩
  have cap := swept_peak first bound C _ mid
  have small := second_peak first bound C
  refine max_le ?_ cap
  change target.size + 4*first.entries.length + 4 ≤ _
  rw [ceiling,Nat.mul_assoc]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish
