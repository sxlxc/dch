module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedBill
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
open DisjointCoreBack (units)
variable {level : Params}
  {f₁ : First a (middle r) elapsed level}
  (d : Passage f₁ s y events div initial final work)
  {ctx : Context q} (c : Records q ctx) {w : SpineBack.Window}

theorem Records.short :
    c.plan.events.length ≤ 2*xs.length+12 := q.selected.batch.count

theorem Records.small_left : c.plan.left.vs.length ≤ 3 := by
  have span := q.selected.choice.west_.span
  exact (congrArg List.length c.inputs.left.plan.1).trans_le span

theorem Records.small_right : c.plan.right.vs.length ≤ 3 := by
  have span := q.selected.choice.east_.span
  exact (congrArg List.length c.inputs.right.plan.1).trans_le span

theorem Records.renewal
    (left : c.left = q.selected.low.blank) (right : c.right = q.selected.high.blank) :
    renewalSize c.plan.left + renewalSize c.plan.right ≤ 14 := by
  have one {d : Bool} {z : Choice job d} {a : z.Input} {k : Slab.Plan}
      (picked : Chosen q.selected.ls q.selected.rs y.heap z)
      (v : k.vs = z.vs) (w : k.w = a.window) (old : k.old = z.cs.map Cut.addr)
      (eq : a = z.blank) : renewalSize k ≤ 7 := by
    rw [renewalSize,v,w,old,eq]
    simp only [Choice.blank,bareWindow,Renew.Window.size,List.length_map,List.length_nil]
    have n := picked.single
    have m := picked.span
    omega
  obtain ⟨l,x,u,_⟩ := c.inputs.left.plan
  obtain ⟨r',y',v,_⟩ := c.inputs.right.plan
  exact Nat.add_le_add (one q.selected.choice.west_ l x u left)
    (one q.selected.choice.east_ r' y' v right)

include d in
theorem Records.units_le (c : Records q) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (left : c.left = q.selected.low.blank) (right : c.right = q.selected.high.blank)
    (run : Join c.plan) :
    c.plan.units run.qs run.rs ≤ (departures run.qs run.rs).length + 100 * Traversal.allowance f₁ := by
  have sites := c.count_le q d edit search
  have reserve := c.renewal q left right
  have one : 1 ≤ Traversal.allowance f₁ := by unfold Traversal.allowance DisjointCoreBack.units;omega
  unfold Plan.units
  omega

include d in
theorem Records.visits_le (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (fresh : w.fresh = feeds q.pass 2) :
    Selective.visits w ≤ (w.dirty false).length + (w.dirty true).length + 80 * Traversal.allowance f₁ := by
  have l := congrArg List.length west
  have r := congrArg List.length east
  have z := congrArg List.length fresh
  rw [q.same_feeds d edit search] at z
  simp only [SpineBack.Window.fresh,List.length_map] at l r z
  have le := (feed_bound d).2
  have small := c.small_left q
  have tiny := c.small_right q
  have one : 1 ≤ Traversal.allowance f₁ := by unfold Traversal.allowance DisjointCoreBack.units;omega
  unfold Selective.visits
  omega

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
