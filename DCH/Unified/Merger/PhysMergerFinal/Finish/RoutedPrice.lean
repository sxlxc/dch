module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SettleBill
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
variable (c : Records q) {w : SpineBack.Window} {α γ m : ℕ} {x : Data} {u' : Name} {g : Heap}

/-- The coefficient for the publication work is doubled to allow the
same loss to pay for both the first scan and the remaining border work. -/
def priceRate (α γ : ℕ) :=
  2*(γ+basePrice+742) + supplement (100+α) 0

private theorem price_eq (α γ : ℕ) :
    supplement (100+α) (priceRate α γ) =
      2 * supplement (100+α) (γ+basePrice+742) := by
  unfold priceRate supplement
  omega

def Records.Charges (run : Join c.plan) (x : Data) (w : SpineBack.Window) (α γ m : ℕ) :=
  ∀ᶠ τ in levels, ∃ first : First a (middle r) elapsed τ,
    ∃ d : Passage first s y events div initial final work, Second.marked τ d.fresh ⊆ marks τ x ∧
      TreeBill (archiveReserve d.fresh) x.reserve m (γ * available first x) ∧
      (departures run.qs run.rs).length ≤ α * available first x ∧
      (w.dirty false).length + (w.dirty true).length ≤ α * available first x

private theorem cap {p z n u : ℕ} (small : u ≤ n) (bound : p ≤ z + 100*u) (cost : z ≤ α*n) :
    p ≤ (100+α)*n := by rw [Nat.add_mul];omega

private theorem charged_time {m n a b t k : ℕ}
    (one : 1 ≤ n) (bill : TreeBill a b m (γ*n))
    (work : k ≤ basePrice + 740 * n) :
    t + (k+1+m) + 1 + (1+MergerReplace.oracleCost)*b ≤
      (1+MergerReplace.oracleCost)*a + t + (γ+basePrice+742)*n := by
  have le := Nat.le_mul_of_pos_right basePrice one
  unfold TreeBill at bill
  rw [Nat.add_mul (γ+basePrice) 742,Nat.add_mul γ]
  omega

theorem Records.redeem_before (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (left : c.left = q.selected.low.blank) (right : c.right = q.selected.high.blank)
    (run : Join c.plan) (logical : BareLogical x J G u')
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (fresh : w.fresh = feeds q.pass 2)
    (bound : α ≤ 99900) (cost : Records.Charges q c run x w α γ m) :
    let P := Traversal.indexed (100+α) (priceRate α γ)
    c.plan.left.space + c.plan.right.space ≤ 6*C_back*(volume I + xs.length) ∧
      0+(elapsed+1+(work+1+(q.time+1+m)))+prep c.plan+
      (c.plan.work run.rs (delivered I J p).length+1+Selective.work w)+P.pricing.balance J G x ≤
      P.pricing.balance I K job.x+(C_back+P.pricing.rate)*units I J xs := by
  intro P
  have room := Traversal.enough (α:=100+α) (by omega)
  constructor
  · have all := (TieBookWrapper.padded edit.pivot.2.2.1 K).and
      (edit.geometry.and (job.post.links.and cost))
    obtain ⟨τ,pad,⟨step,_⟩,⟨_,geo,_⟩,first,d,kept,_,queue,_⟩ := all.exists
    exact Traversal.space (cap (Nat.le_add_right ..) (c.units_le q d edit search left right run) queue)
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
  have pay := Traversal.costs i u (cap room (c.units_le q d edit search left right run) queue)
    (cap (u:=Traversal.allowance first) room
      ((c.visits_le q d edit search west east fresh).trans (by omega)) pins)
    (joined_work run.joined p I J (c.short q)) (Selective.linear w) pre
  unfold TreeBill fuel supplement
  omega

theorem Records.redeem (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (left : c.left = q.selected.low.blank) (right : c.right = q.selected.high.blank)
    (run : Join c.plan) (logical : Logical x J G u')
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (fresh : w.fresh = feeds q.pass 2)
    (bound : α ≤ 99900) (cost : Records.Charges q c run x w α γ m) :
    let P := Traversal.indexed (100+α) (priceRate α γ)
    Redeemed P I J G p xs (P.pricing.balance I K job.x) 0
      (elapsed+1+(work+1+(q.time+1+m))) c.plan run w x w.visits := by
  exact .inr (Records.redeem_before q c edit search left right run logical.bare west east fresh bound cost)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
