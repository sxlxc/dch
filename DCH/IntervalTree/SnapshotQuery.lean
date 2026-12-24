module

public import DCH.IntervalTree.Snapshot
import Mathlib.Tactic

/-! From an arbitrary finite family of blocks to answers of the two
directed descents and the vertical check. Reflected blocks are rebuilt
in their own slope order. Query charges concern the resulting indexes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Snapshot
open Envelope BTree Cslib.Algorithms.Lean
open scoped Classical

def reflected (bs : Finset (Finset Point)) := bs.image (Finset.image reflectSlope)

theorem reflected_union (bs : Finset (Finset Point)) :
    (reflected bs).biUnion id = (bs.biUnion id).image reflectSlope := by
  simp [reflected,Finset.image_biUnion,Finset.biUnion_image]

def query {g} (hg : 2 ≤ g) (bs : Finset (Finset Point)) (h : ℕ) (sv : SecondaryVertical)
    (sd : SecondaryQuery) (q : Point) : TimeM ℕ IntervalAnswer :=
  fullQuery (decide (bs.biUnion id = ∅)) (index hg bs h) (index hg (reflected bs) h) sv sd q

theorem query_correct {g} (hg : 2 ≤ g) (bs : Finset (Finset Point)) (h : ℕ) (pos : 0 < h)
    (sv : SecondaryVertical) (sd : SecondaryQuery) (q : Point) :
    let ans := (query hg bs h sv sd q).ret
    ans.region q = activity (bs.biUnion id) q ∧ (ans = .empty ↔ activity (bs.biUnion id) q = ∅) := by
  obtain ⟨ordered,cover⟩ := index_correct hg bs h pos
  obtain ⟨revOrd,revCov⟩ := index_correct hg (reflected bs) h pos
  rw [reflected_union] at revOrd revCov
  exact fullQuery_correct _ _ (by simp) _ _ ordered cover revOrd (fun ne => revCov (ne.image _)) sv sd q

theorem index_budget {g} (hg : 2 ≤ g) (bs : Finset (Finset Point)) (h K : ℕ) :
    (index hg bs h).queryBudget K ≤
      (Nat.log g (tree hg bs h).keys.length + 2) * levelCost g K + 1 := by
  let t := tree hg bs h
  have bound := t.query_budget hg (bucket (t.layout hg) bs h) K
  have depth : t.height+1 ≤ Nat.log g t.keys.length + 2 := by have := t.height_bound hg; omega
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ depth) 1)

theorem query_cost {g} (hg : 2 ≤ g) (bs : Finset (Finset Point)) (h K : ℕ)
    (sv : SecondaryVertical) (sd : SecondaryQuery) (q : Point)
    (vert : ∀ x, (index hg bs h).Fits (fun B => (sv.query B x).time ≤ K))
    (fwd : (index hg bs h).Fits (fun B => (sd.query B q).time ≤ K))
    (back : (index hg (reflected bs) h).Fits (fun B => (sd.query B (reflectSlope q)).time ≤ K)) :
    let N := max (tree hg bs h).keys.length (tree hg (reflected bs) h).keys.length
    (query hg bs h sv sd q).time ≤ 3*(Nat.log g N+2)*levelCost g K+6 := by
  let f := (tree hg bs h).keys.length
  let r := (tree hg (reflected bs) h).keys.length
  have c := fullQuery_cost (decide (bs.biUnion id = ∅)) _ _ sv sd q K K vert fwd back
  have bf := index_budget hg bs h K
  have br := index_budget hg (reflected bs) h K
  have left := Nat.mul_le_mul_right (levelCost g K) (Nat.add_le_add_right (Nat.log_mono_right (b := g) (le_max_left f r)) 2)
  have right := Nat.mul_le_mul_right (levelCost g K) (Nat.add_le_add_right (Nat.log_mono_right (b := g) (le_max_right f r)) 2)
  change _ ≤ (Nat.log g f+2)*levelCost g K+1 at bf
  change _ ≤ (Nat.log g r+2)*levelCost g K+1 at br
  change (fullQuery _ _ _ _ _ _).time ≤ 3*(Nat.log g (max f r)+2)*levelCost g K+6
  rw [Nat.mul_assoc]
  omega

end DCH.IntervalTree.Snapshot
