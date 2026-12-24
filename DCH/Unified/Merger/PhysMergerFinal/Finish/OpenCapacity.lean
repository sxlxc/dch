module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWorkspace
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SecondPeak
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
set_option maxRecDepth 16384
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


open EnclosedSpan.SweepEdges (openRoom)

/-- Each round includes one scan and one normalization. The remaining buffer
covers the two register maps and a fixed staging area. -/
def roundSpace := 5 * openRoom
def addSpace := 4 * roundSpace + 2 * 4096 + 4096

def openPeak (q : Routed r y events div initial final s a elapsed work) :=
  q.output.size + addSpace * (volume I + xs.length)

theorem openPeak.limit {C A : ℕ}
    (cap : y.size ≤ ceiling C * (volume I + xs.length) + f.keys.card)
    (room : C + addSpace ≤ A) :
    openPeak q ≤ ceiling A * (volume I + xs.length) + f.keys.card := by
  have amt : ceiling C + addSpace ≤ ceiling A := by
    unfold ceiling secondSpace
    omega
  have n := Nat.mul_le_mul_right (volume I + xs.length) amt
  rw [Nat.add_mul] at n
  rw [openPeak,q.size]
  omega

private theorem round_bound {now init i k n r : ℕ} (small : now ≤ init + i*r*n + k)
    (step : i < 4) (fixed : k ≤ 2*4096 + 4096) (pos : 1 ≤ n) :
    now + r*n ≤ init + (4*r+2*4096+4096)*n := by
  have le := Nat.mul_le_mul_right (r*n) step
  rw [Nat.succ_mul] at le
  rw [Nat.mul_assoc] at small
  rw [Nat.add_mul,Nat.add_mul _ (2*4096),Nat.mul_assoc 4]
  omega

theorem openPeak.round {now i k : ℕ} (small : now ≤ q.output.size + i*roundSpace*(volume I+xs.length) + k)
    (step : i < 4) (fixed : k ≤ 2*4096 + 4096) :
    now + roundSpace*(volume I+xs.length) ≤ openPeak q :=
  round_bound small step fixed (by unfold volume;omega)

private theorem finish_bound {now init k n r : ℕ}
    (small : now ≤ init + 4*r*n + k)
    (fixed : k ≤ 2*4096 + 4096) (pos : 1 ≤ n) :
    now ≤ init + (4*r+2*4096+4096)*n := by
  rw [Nat.add_mul,Nat.add_mul _ (2*4096)]
  omega

theorem openPeak.finish {now k : ℕ}
    (small : now ≤ q.output.size + 4*roundSpace*(volume I+xs.length) + k)
    (fixed : k ≤ 2*4096 + 4096) : now ≤ openPeak q :=
  finish_bound small fixed (by unfold volume;omega)

theorem roundSpace.step {now now' i k n : ℕ}
    (before : now ≤ n + i*roundSpace*(volume I+xs.length) + k)
    (next : now' ≤ now + roundSpace*(volume I+xs.length)) :
    now' ≤ n + (i+1)*roundSpace*(volume I+xs.length) + k := by
  rw [Nat.succ_mul,Nat.add_mul]
  omega

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
