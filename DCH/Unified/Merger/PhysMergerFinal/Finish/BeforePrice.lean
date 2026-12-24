module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePublication
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedPrice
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
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open GuardWindow.Queue (departures)
open MergerCharges
open Traversal (available supplement indexed)
variable (c : Records q) {w : SpineBack.Window} {α γ m : ℕ} {x : Data} {u' : Name} {g : Heap}


theorem Records.reserve (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (run : Join c.plan)
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (fresh : w.fresh = feeds q.pass 2)
    (cost : Records.Charges q c run x w α γ m) :
    Records.Charges q c run x w α (γ + Before.price * (100+α))
      (m + Before.price*w.sites.mid.length) := by
  filter_upwards [cost] with τ history
  obtain ⟨first,d,kept,extra,queue,pins⟩ := history
  refine ⟨first,d,kept,?_,queue,pins⟩
  have room : Traversal.allowance first ≤ available first x := Nat.le_add_right _ _
  have visits := c.visits_le q d edit search west east fresh
  have small : w.sites.mid.length ≤ (100+α) * available first x := by
    unfold Selective.visits at visits
    rw [Nat.add_mul]
    omega
  have add := Nat.mul_le_mul_left Before.price small
  unfold TreeBill at *
  rw [Nat.add_mul γ,Nat.mul_assoc Before.price]
  omega

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
