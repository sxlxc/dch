module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Index
import Mathlib.Tactic

/-! For the bounded worklist each individual search can be charged to the total drop in the stationary side's potential. The final bound multiplies by the fixed number of slots. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open Historical

def drop (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (old new : Finset Point) (csp : ℕ) :=
  ∑ v ∈ oldInner w τ, phaseDrop (oldInner w τ) (oldOuter w τ) (edited w τ) old new csp v

def unitCost := selectTime + 3 + overhead + Inward.charge true + Inward.charge false

def Paid (w : Work root I J K G u b flip p xs h f src out) (n rate : ℕ) :=
  ∀ᶠ τ in levels, ∀ old new csp, n ≤ rate * (1 + xs.length + drop w τ old new csp)

theorem Paid.add {n m a c : ℕ} (one : Paid w n a) (two : Paid w m c) :
    Paid w (n+1+m) (a+1+c) := by
  filter_upwards [one,two] with τ left right
  intro old new csp
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  have := left old new csp
  have := right old new csp
  omega

theorem paid_const (w : Work root I J K G u b flip p xs h f src out) {n m : ℕ} (bound : n ≤ m) :
    Paid w n m := by
  filter_upwards with τ
  intro old new csp
  exact bound.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem paid_search {n : ℕ} (mem : z ∈ stream false w.hist) (scan : Scanned w z back s n) :
    Paid w n (Inward.charge (!back)) := by
  filter_upwards [w.ordered,scan] with τ data ok
  obtain ⟨_,_,_,_,_,_,order,_⟩ := data
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  obtain ⟨_,_,budget,paid⟩ := ok i j lo hi
  intro old new csp
  have le : intervalWeight (oldInner w τ)
      (phaseDrop (oldInner w τ) (oldOuter w τ) (edited w τ) old new csp) i.point.1 j.point.1 ≤
      drop w τ old new csp := by
    apply Finset.sum_le_sum
    intro v _
    split <;> simp
  refine paid.trans (Nat.mul_le_mul_left _ ((budget.paid old new csp).trans ?_))
  exact (Nat.add_le_add_right (Nat.add_le_add_right le xs.length) 1).trans (by omega)

private theorem total {n m k b c a d e : ℕ} (choice : b ≤ c+d)
    (paid : n ≤ b*(1+m+k)) :
    e+1+(a*(1+m)+n+1+1) ≤ (e+3+a+c+d)*(1+m+k) := by
  have all := paid.trans (Nat.mul_le_mul_right (1+m+k) choice)
  have sl := Nat.mul_le_mul_left a (show 1+m ≤ 1+m+k by omega)
  have fixed := Nat.le_mul_of_pos_right (e+3) (show 0 < 1+m+k by omega)
  rw [Nat.add_mul] at all
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

def slotTime (n k : ℕ) := selectTime + 1 + (overhead * (1+n) + k + 1 + 1)

theorem paid_search_all {n : ℕ} (mem : z ∈ stream false w.hist) (scan : Scanned w z back s n) :
    Paid w (slotTime xs.length n) unitCost := by
  filter_upwards [paid_search mem scan] with τ ok
  intro old new csp
  exact total (b:=Inward.charge (!back)) (by cases back;exact Nat.le_add_right ..;exact Nat.le_add_left ..)
    (ok old new csp)

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
