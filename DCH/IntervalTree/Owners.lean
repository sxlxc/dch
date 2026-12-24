module

public import DCH.IntervalTree.Route
import Mathlib.Tactic

/-! Relocating actual and canonical occupants when a node of the interval
tree splits. Canonical occupants are recomputed from their old chunks.
Actual occupants of the destroyed secondary are reinserted if active. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Finset Set
open scoped Classical

variable {ν : Type*} [DecidableEq ν]

def splitOwners (u : ν) (actual nextCanonical : Owners ν) (q : Point) :=
  if actual q = some u then nextCanonical q else actual q

theorem split_spans (S : Finset Point) (I : Point → Set ℝ) (u : ν)
    (before after : ν → Set ℝ) (actual nextCanonical : Owners ν)
    (valid : SpansActive S before I actual) (home : SpansActive S after I nextCanonical)
    (survive : ∀ v, v ≠ u → before v ⊆ after v) :
    SpansActive S after I (splitOwners u actual nextCanonical) := by
  intro p hp hI
  obtain ⟨v,hv,hspan⟩ := valid p hp hI
  by_cases eq : v = u
  · obtain ⟨w,hw,hfit⟩ := home p hp hI
    exact ⟨w,by simp [splitOwners,hv,eq,hw],hfit⟩
  · exact ⟨v,by simp [splitOwners,hv,eq],hspan.trans (survive v eq)⟩

/-- Lines arriving during a split settle immediately. Lines away from the
split whose old canonical node survived need no change of classification. -/
theorem split_exceptions (S : Finset Point) (actual old new : Owners ν) (u v : ν)
    (stable : ∀ p ∈ S, old p ≠ some u → new p = old p) :
    exceptional S (splitOwners u actual new) new v ⊆ exceptional S actual old v := by
  intro p hp
  simp only [exceptional,occupants,mem_filter] at hp ⊢
  obtain ⟨⟨mem,addr⟩,exc⟩ := hp
  have different : actual p ≠ some u := by
    intro h
    exact exc (by simpa [splitOwners,h] using addr)
  have placed : actual p = some v := by simpa [splitOwners,different] using addr
  refine ⟨⟨mem,placed⟩,?_⟩
  intro was
  have survives : old p ≠ some u := was ▸ (placed ▸ different)
  exact exc ((stable p mem survives).trans was)

/-- Splitting a secondary examines its two actual lists (canonical and
physical). Their sizes are controlled by the canonical population before
the split, even if many lines are about to change owners. -/
theorem split_scan_size (S : Finset Point) (actual canonical : Owners ν) (u : ν)
    (density : (occupants S actual u).card ≤ 2*(settled S actual canonical u).card) :
    (occupants S actual u).card + (occupants S canonical u).card ≤ 3*(occupants S canonical u).card := by
  have sub : settled S actual canonical u ⊆ occupants S canonical u := by
    intro p h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have := Finset.card_le_card sub
  omega

/-- Per-edit relation for recording a newly exceptional actual owner. Count
one creation only on a transition from settled or absent to exceptional. -/
def changed (S : Finset Point) (a h b k : Owners ν) (u : ν) : Finset Point :=
  exceptional S b k u \ exceptional S a h u

theorem dirty_rebuild_credit (S : Finset Point) (a h b k : Owners ν) (u : ν) :
    let fresh := changed S a h b k u
    let d := Dirty S b k
    let c := @cleanOwners ν d (Classical.decPred d) b k
    (if d u then (occupants S b u).card else 0) + 2*(exceptional S c k u).card ≤
      2*(exceptional S a h u).card + 2*fresh.card := by
  classical
  dsimp only
  have e := exceptional_clean S (Dirty S b k) b k u
  have bound : (exceptional S b k u).card ≤ (exceptional S a h u).card + (changed S a h b k u).card := by
    have := card_sdiff_add_card_inter (exceptional S b k u) (exceptional S a h u)
    have := Finset.card_le_card (Finset.inter_subset_right :
      (exceptional S b k u ∩ exceptional S a h u) ⊆ exceptional S a h u)
    unfold changed; omega
  by_cases cleanup : Dirty S b k u
  · have work := clean_work _ _ _ _ cleanup
    rw [ite_eq_left cleanup,e,ite_eq_left cleanup,Finset.card_empty]
    omega
  · rw [ite_eq_right cleanup,e,ite_eq_right cleanup]
    omega

end DCH.IntervalTree
