module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePrice
import all DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedPrice
import all DCH.Unified.Merger.PhysMergerFinal.Finish.Redemption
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

variable {w : SpineBack.Window} {α γ m : ℕ} {x : Data} {u' : Name}
  {plan : DisjointCoreBack.Plan}

/-- Cost of all border edits and spine rewrites between the two passes and the final join. -/
def OpenCharges (_q : Routed r y events div initial final s a elapsed work)
    (x : Data) (nodes visits α γ m : ℕ) :=
  ∀ᶠ τ in levels, ∃ first : First a (middle r) elapsed τ,
    ∃ d : Passage first s y events div initial final work, Second.marked τ d.fresh ⊆ marks τ x ∧
      TreeBill (archiveReserve d.fresh) x.reserve m (γ * available first x) ∧
      nodes ≤ (100+α) * available first x ∧
      visits ≤ (100+α) * available first x

theorem OpenCharges.reserve {nodes : ℕ}
    (cost : OpenCharges q x nodes (Selective.visits w) α γ m) :
    OpenCharges q x nodes (Selective.visits w) α (γ + Before.price * (100+α))
      (m + Before.price*w.sites.mid.length) := by
  filter_upwards [cost] with τ history
  obtain ⟨first,d,kept,extra,queue,pins⟩ := history
  refine ⟨first,d,kept,?_,queue,pins⟩
  have small : w.sites.mid.length ≤ (100+α)*available first x := by
    unfold Selective.visits at pins
    omega
  have add := Nat.mul_le_mul_left Before.price small
  unfold TreeBill at *
  rw [Nat.add_mul γ,Nat.mul_assoc Before.price]
  omega

private theorem redeem_open_aux (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (run : Join plan) (logical : BareLogical x J G u')
    (short : plan.events.length ≤ 2*xs.length+12)
    (bound : α ≤ 99900) (cost : OpenCharges q x (plan.units run.qs run.rs) (Selective.visits w) α γ m) :
    let P := Traversal.indexed (100+α) (priceRate α γ)
    plan.left.space + plan.right.space ≤ 6*C_back*(volume I + xs.length) ∧
      0+(elapsed+1+(work+1+(q.time+1+m)))+prep plan+
      (plan.work run.rs (delivered I J p).length+1+Selective.work w)+P.pricing.balance J G x ≤
      P.pricing.balance I K job.x+(C_back+P.pricing.rate)*units I J xs := by
  intro P
  have room := Traversal.enough (α:=100+α) (by omega)
  constructor
  · have all := (TieBookWrapper.padded edit.pivot.2.2.1 K).and
      (edit.geometry.and (job.post.links.and cost))
    obtain ⟨τ,pad,⟨step,_⟩,⟨_,geo,_⟩,first,d,kept,_,queue,_⟩ := all.exists
    exact Traversal.space queue
      (Traversal.windowBound d edit step geo kept pad) room
  let fuel := supplement (100+α) (γ+basePrice+742)
  change _ + Traversal.balance (Traversal.rate + supplement (100+α) (priceRate α γ)) J G x ≤
    Traversal.balance (Traversal.rate + supplement (100+α) (priceRate α γ)) I K job.x +
      (C_back + (Traversal.timeRate Traversal.rate +
        104*supplement (100+α) (priceRate α γ))) * units I J xs
  rw [price_eq]
  apply le_trans _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ C_back)) _)
  apply Traversal.settle_bill edit logical (a:=a) (target:=middle r) (elapsed:=elapsed)
    (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final)
    (work:=work) (r:=fuel)
  filter_upwards [cost] with τ history
  obtain ⟨first,d,kept,extra,queue,pins⟩ := history
  refine ⟨first,d,kept,?_⟩
  have room : Traversal.allowance first ≤ available first x := Nat.le_add_right _ _
  have i : 1 ≤ units I J xs := by unfold DisjointCoreBack.units;omega
  have u : units I J xs ≤ available first x := by unfold available Traversal.allowance;omega
  have time := (q.time_le d edit search).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 740 room) _)
  have pre := charged_time (t:=elapsed+1+work) (i.trans u) extra time
  have pay := Traversal.costs i u queue
    pins
    (joined_work run.joined p I J short) (Selective.linear w) pre
  unfold TreeBill fuel supplement
  omega

theorem redeem_open (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (run : Join plan) (logical : BareLogical x J G u')
    (short : plan.events.length ≤ 2*xs.length+12)
    (bound : α ≤ 99900) (cost : OpenCharges q x (plan.units run.qs run.rs) (Selective.visits w) α γ m) :
    let P := Traversal.indexed (100+α) (priceRate α (γ + Before.price * (100+α)))
    plan.left.space + plan.right.space ≤ 6*C_back*(volume I + xs.length) ∧
      0+(elapsed+1+(work+1+(q.time+1+m)))+prep plan+
      (plan.work run.rs (delivered I J p).length+1)+
      (P.pricing.balance J G x + Before.price * w.sites.mid.length + Selective.work w) ≤
      P.pricing.balance I K job.x+(C_back+P.pricing.rate)*units I J xs := by
  intro P
  obtain ⟨slabs,paid⟩ := redeem_open_aux q edit search run logical short bound
    (OpenCharges.reserve q cost)
  refine ⟨slabs,?_⟩
  apply le_trans _ paid
  dsimp only [P]
  omega

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
