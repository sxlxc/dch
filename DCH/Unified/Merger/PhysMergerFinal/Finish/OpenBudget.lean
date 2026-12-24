module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCount
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerSelections
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFeeds
import Mathlib.Tactic

/-! Compose border payments with normalization, reversal and relinking of each stack. -/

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


open MergerCharges MergerReplace
open Traversal (available)
namespace EnclosedSpan

def OpenBudget (first : First a target elapsed τ) (finalX : Data)
    (old : ℕ) (ys : List SiteData) (time rate rows : ℕ) : Prop :=
  Second.marked τ ys ⊆ marks τ finalX →
    TreeBill old (archiveReserve ys) time (rate * available first finalX) ∧
    ys.length ≤ rows * available first finalX

namespace OpenBudget
variable {x : Data} {old price rows time q v w m n : ℕ} {ys zs : List SiteData}

theorem one (first : First a target elapsed τ) (x : Data) : 1 ≤ available first x := by
  unfold Traversal.available Traversal.allowance DisjointCoreBack.units
  omega

theorem nil (first : First a target elapsed τ) (x : Data) : OpenBudget first x 0 [] 0 0 0 := by
  intro _
  simp [TreeBill,archiveReserve]

theorem append (l : OpenBudget first x old ys time price rows)
    (r : OpenBudget first x q zs v w m) :
    OpenBudget first x (old + q) (ys ++ zs) (time + v) (price + w) (rows + m) := by
  intro marked
  rw [Selection.appended] at marked
  obtain ⟨lpay,lc⟩ := l (Finset.Subset.trans Finset.subset_union_left marked)
  obtain ⟨rpay,rc⟩ := r (Finset.Subset.trans Finset.subset_union_right marked)
  rw [Nat.add_mul,Nat.add_mul,List.length_append]
  refine ⟨?_,Nat.add_le_add lc rc⟩
  simpa only [archiveReserve,List.map_append,List.sum_append] using lpay.parallel rpay

theorem raise (l : OpenBudget first x old ys time price rows)
    (extra : n ≤ v * available first x)
    (t : m ≤ time + n) (p : price + v ≤ q) (r : rows ≤ w) :
    OpenBudget first x old ys m q w := by
  intro marked
  obtain ⟨bill,hys⟩ := l marked
  refine ⟨?_,hys.trans (Nat.mul_le_mul_right _ r)⟩
  have h := Nat.mul_le_mul_right (available first x) p
  rw [Nat.add_mul] at h
  unfold TreeBill at bill ⊢
  omega

theorem overhead (l : OpenBudget first x old ys time price rows) (extra : ℕ) :
    OpenBudget first x old ys (extra + time) (price + extra) rows := by
  apply l.raise (n:=extra) (v:=extra) _ (le_of_eq (Nat.add_comm _ _)) le_rfl le_rfl
  simpa using Nat.mul_le_mul_left extra (one first x)

def formatPrice (rows : ℕ) :=
  (1 + oracleCost) * ((Normal.unitPrice + 15) * rows + 12)

theorem format (l : OpenBudget first x old ys time price rows)
    (change : List.Forall₂ Normal.Change ys zs)
    (fee : n + archiveReserve zs ≤ archiveReserve ys + (Normal.unitPrice + 15) * ys.length + 12) :
    OpenBudget first x old zs (time + n) (price + formatPrice rows) rows := by
  intro marked
  rw [Passage.marked_changed change] at marked
  obtain ⟨bill,hys⟩ := l marked
  refine ⟨?_,by rwa [← change.length_eq]⟩
  have avail := one first x
  have sz : n + archiveReserve zs ≤ archiveReserve ys +
      ((Normal.unitPrice + 15) * rows + 12) * available first x := by
    have aux := Nat.mul_le_mul_left (Normal.unitPrice + 15) hys
    have aux' := Nat.mul_le_mul_left 12 avail
    rw [Nat.add_mul _ 12, Nat.mul_assoc]
    omega
  rw [Nat.add_mul price,formatPrice,Nat.mul_assoc (1 + oracleCost)]
  exact bill.seq (TreeBill.weighted sz)

end OpenBudget
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
