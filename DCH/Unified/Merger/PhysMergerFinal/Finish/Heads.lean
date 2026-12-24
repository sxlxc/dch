module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepMap
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFinish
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

open FingerTree24Mut (Step)
open Refine (main packed)
namespace Heads
abbrev register := Banks.right R_tp (R_win+R_tp)
def keep : Step (R_tp+(R_win+R_tp)) 10 := .seqList [
  .copy (main (slot (cell 31))) (register 0),
  .copy (main (slot (DisjointCoreTwoPhase.arg 3))) (register 1),
  .copy (main (slot (cell 32))) (register 2)]

def recorded (s : DisjointCoreTwoPhase.State) (v : Refine.Scratch) :=
  Function.update (Function.update (Function.update v 0 (DisjointCoreTwoPhase.saved s (cell 31)))
    1 (DisjointCoreTwoPhase.saved s (DisjointCoreTwoPhase.arg 3)))
      2 (DisjointCoreTwoPhase.saved s (cell 32))

theorem keep_runs (s : DisjointCoreTwoPhase.State) (v : Refine.Scratch) :
    (keep.toRoutine (main (port 27))).Runs (packed s v) (packed s (recorded s v)) 5 s.size := by
  have ev : keep.exec (packed s v) = some (packed s (recorded s v)) := by
    simp only [keep,Step.seqList,Step.exec,Option.bind_some,packed,main,register,
      Banks.left_reg,Banks.put_right]
    rfl
  exact (Step.sound _ _ ev).1

def program (b : Bool) : Refine.Code := .seq (main (port 27)) (Normal.sweep b)
  (.seq (main (port 27)) (keep.toRoutine (main (port 27))) (Reverse.publish.bank (R_win+R_tp)))

theorem recorded_runs {first : First a target elapsed τ}
    (p : Normal.Completed first s y events div J.points initial final work) :
    (program b).Runs (packed s initial) (packed y (recorded p.t final)) (work+6)
      (Normal.limit s.size (Reverse.Indexed.slack xs.length (Reverse.bands first).length) f.keys.card) := by
  have go := Routine.seq_runs (main (port 27)) p.sweep (Routine.seq_runs (main (port 27))
    (keep_runs p.t final) (Reverse.publish.bank_runs (recorded p.t final) p.posting))
  have le : p.t.size ≤ Normal.limit s.size (Reverse.Indexed.slack xs.length (Reverse.bands first).length) f.keys.card :=
    p.sweep.output_size
  exact go.mono (by have := p.cost;omega) (max_le le_rfl (max_le le le))

end Heads

end DCH.Unified.Merger.PhysMergerFinal.Finish
