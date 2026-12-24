module

public import DCH.Merger.SpliceBypass
import Mathlib.Tactic

/-! # The outside neighbors of a finite transverse crossing

The order of the incident slopes fixes which input owns each union
contact. The facing vertices of the two crossing edges then bound
the contacts and supply locally outside starting inputs for the walk.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set

/-- At a proper crossing, the chain with the smaller incident slope is
above on the left and owns the left bridge contact. -/
theorem transverse_sources {A B : Finset Point} {a b c d e : Point}
    (ab : Adjacent (upperVertices A) a b) (cd : Adjacent (upperVertices B) c d)
    (xa : e.1 ∈ Ioo a.1 b.1) (xb : e.1 ∈ Ioo c.1 d.1)
    (ya : e.2 = edgeHeight a b e.1) (yb : e.2 = edgeHeight c d e.1)
    (order : edgeSlope a b < edgeSlope c d) :
    ∃ l r : Point, Adjacent (upperVertices (A ∪ B : Finset Point)) l r ∧ l ∈ A ∧ r ∈ B ∧
      l.1 ≤ a.1 ∧ d.1 ≤ r.1 ∧ a ∉ upperClosure B ∧ d ∉ upperClosure A := by
  obtain ⟨⟨l,r⟩,⟨edge,span,colors⟩,_⟩ := transverse_crossing_bridge ab cd xa xb ya yb order.ne
  let t := edgeSlope l r
  have eq : dual l t = dual r t := dual_eq_slope edge.2.2.1
  have eA : e ∈ upperClosure A := (mem_upperClosure_over_edge ab ⟨xa.1.le,xa.2.le⟩).mpr ya.le
  have eU : e ∈ upperClosure (A ∪ B : Finset Point) := upperClosure_mono
    (show (↑A : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_left) eA
  have sup : dual l t ≤ dual e t := (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge e eU)
  have height {x y z : Point} (he : e.2 = edgeHeight x y e.1) (h : z.2 ≤ edgeHeight x y z.1) :
      z.2-e.2 ≤ edgeSlope x y*(z.1-e.1) := by
    unfold edgeHeight at he h
    linarith
  have owners : l ∈ A ∧ r ∈ B := by
    rcases colors with good | bad
    · exact ⟨good.1,good.2.2.1⟩
    have hl := height yb (upperEdge_support cd l (subset_upperClosure _ bad.1))
    have hr := height ya (upperEdge_support ab r (subset_upperClosure _ bad.2.2.1))
    have sl : edgeSlope c d ≤ t := by
      by_contra! small
      unfold dual at sup
      nlinarith [mul_pos (sub_pos.mpr span.1) (sub_pos.mpr small)]
    have sr : t ≤ edgeSlope a b := by
      by_contra! large
      have bound := eq ▸ sup
      unfold dual at bound
      nlinarith [mul_pos (sub_pos.mpr span.2) (sub_pos.mpr large)]
    exact (order.not_ge (sl.trans sr)).elim
  have vl : l ∈ upperVertices A := upperVertex_persists (upperClosure_mono
    (show (↑A : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_left)) edge.1 owners.1
  have vr : r ∈ upperVertices B := upperVertex_persists (upperClosure_mono
    (show (↑B : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_right)) edge.2.1 owners.2
  refine ⟨l,r,edge,owners.1,owners.2,?_,?_,?_,?_⟩
  · exact le_of_not_gt (fun inside => (span.1.trans xa.2).not_ge (ab.2.2.2 l vl inside))
  · exact cd.2.2.2 r vr (xb.1.trans span.2)
  · intro ha
    have low := height yb (upperEdge_support cd a ha)
    unfold edgeHeight at ya
    nlinarith [mul_pos (sub_pos.mpr xa.1) (sub_pos.mpr order)]
  · intro hd
    have low := height ya (upperEdge_support ab d hd)
    have atD := (Overlay.Edge.on_right (e := ⟨c,d⟩) (Or.inl cd.2.2.1)).2
    change d.2 = edgeHeight c d d.1 at atD
    unfold edgeHeight at yb atD
    nlinarith [mul_pos (sub_pos.mpr xb.2) (sub_pos.mpr order)]

end DCH.Merger
