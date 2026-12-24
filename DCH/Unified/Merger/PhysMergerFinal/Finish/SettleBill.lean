module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Available
import all DCH.Unified.Merger.PhysMergerFinal.Finish.ForwardBalance
import Mathlib.Tactic

/-! Additional border scans may consume the same origins as a bridge
search or the mixed sweep. The union of all phase decreases is a common
upper bound. The rate is multiplied by a constant for repeated scans. -/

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

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

open MergerReplace

open CertRefine (credit credit_le)

namespace Traversal

variable {x : Data} {ρ fee : ℕ}


def markedCapital (_first : First a target elapsed τ) (x : Data) (reserve : ℕ) :=
  Passage.account (painted τ J G) (marks τ x) reserve +
    rate * extra (painted τ J G) (marks τ x)

theorem selected_step (d : Passage first s y events div initial final work)
    (now : Current job τ) (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (saved : Second.marked τ d.fresh ⊆ marks τ x) :
    frontTime xs + (elapsed+1+work) + markedCapital first x (archiveReserve d.fresh) ≤
      capital rate I K job.x τ + timeRate rate * (1 + xs.length) := by
  have limit := (Finset.card_le_card (Selection.overlap first step geo)).trans (prior_small first)
  have total := d.account_bound now step (preserved d saved) (d.selected.trans saved) limit
  have eq : archiveReserve d.fresh = archiveReserve (d.result.fresh.map Prod.snd) + untouched job := by
    simp [archiveReserve,Passage.fresh,untouched]
  obtain ⟨_,_,_,bill⟩ := charged first
  rw [eq,←Nat.add_zero (capital rate I K job.x τ + _)]
  exact add_cost _ _ _ _ _ _ _ _ _ _ _ _ _ 0 total (opening_moves job)
    (debit d step geo saved).1 (by rw [Nat.add_zero];exact bill)

private theorem pay_more {a n m k l z t v r h c q u p b : ℕ}
    (small : z ≤ n)
    (pay : t+v ≤ u+a*z)
    (bill : m+b ≤ p + (t+r*(n+k+l)))
    (low : h+k ≤ c+103*z) (high : h+l ≤ c+103*z)
    (left : q+p ≤ v+b+(2*r)*h) :
    m+q ≤ u+(2*r)*c+(a+104*(2*r))*n := by
  have aux := Nat.mul_le_mul_left a small
  have both := Nat.mul_le_mul_left r (show 2*h+k+l ≤ 2*c+206*n by omega)
  ring_nf at aux both bill left ⊢
  omega

variable {u' : Name}

theorem settle_bill (edit : PerturbedEdit I K b p xs J G flip)
    (logical : BareLogical x J G u') {m r : ℕ}
    (output : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      ∃ d : Passage first s y events div initial final work, Second.marked τ d.fresh ⊆ marks τ x ∧
        TreeBill (archiveReserve d.fresh) x.reserve m
          (frontTime xs + (elapsed + 1 + work) + r * available first x)) :
    m + balance (rate+2*r) J G x ≤ balance (rate+2*r) I K job.x +
      (timeRate rate + 104*(2*r)) * units I J xs := by
  have old := near (rate+2*r) edit.pivot.2.2.1 K job.x
  have all := (current job logical.legal).and
    (edit.geometry.and (job.post.links.and ((settled (rate+2*r) logical.legal G x).and output)))
  obtain ⟨τ,less,now,⟨step,_⟩,⟨_,geo,_⟩,new,first,d,saved,cost⟩ :=
    (old.and_eventually all).exists
  have trace := selected_step d now step geo saved
  obtain ⟨low,high⟩ := debit d step geo saved
  have more {x : Data} {J : Inputs} {G : Finset Point} :
      capital (rate+2*r) J G x τ = capital rate J G x τ + 2*r * extra (painted τ J G) (marks τ x) := by
    rw [capital,capital,Nat.add_mul,Nat.add_assoc]
  rw [more] at less new
  let debt := (1+oracleCost)*archiveReserve d.fresh
  let next := (1+oracleCost)*x.reserve
  have side : balance (rate+2*r) J G x + debt ≤
      markedCapital first x (archiveReserve d.fresh) + next +
        2*r * extra (painted τ J G) (marks τ x) := by
    unfold capital Passage.capital Passage.account at new
    unfold markedCapital Passage.account debt next
    omega
  have base : 1+xs.length ≤ units I J xs := Nat.le_add_right _ _
  have combined := pay_more (m:=m) (b:=next) (p:=debt) (r:=r)
    (k:=first.pass.picked+damage job τ) (l:=(losses first x).card)
    (h:=extra (painted τ J G) (marks τ x)) (c:=extra (painted τ I K) (marks τ job.x))
    base trace (by unfold TreeBill available allowance at cost;rw [Nat.add_assoc _ first.pass.picked] at cost;exact cost)
    (by omega) (by omega) side
  exact combined.trans (Nat.add_le_add_right less _)

end Traversal

end DCH.Unified.Merger.PhysMergerFinal.Finish
