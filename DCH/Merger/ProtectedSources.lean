module

public import DCH.Merger.EventCases
import Mathlib.Tactic

/-! # Which old locally outside inputs lie between an equality and its contact

An old mixed union edge with two finite crossing edges fixes the arcs
protected by its two source records. A locally outside vertex under the
bridge lies on the part from its own contact to the corresponding outside
neighbor of the equality.
-/

@[expose] public section
namespace DCH.Merger
open Set

private theorem equality_at {S : Finset Point} {a b e : Point}
    (ab : Adjacent (upperVertices S) a b) (span : e.1 ∈ Ioo a.1 b.1)
    (high : e.2 = edgeHeight a b e.1) : e ∈ upperHull S := by
  have closure := (mem_upperClosure_over_edge ab ⟨span.1.le,span.2.le⟩).mpr high.le
  have top := Overlay.closure_iff_roof.mp closure
  have mem : (e.1,Overlay.roof (UpperChain S) e.1) ∈ upperClosure S :=
    Overlay.closure_iff_roof.mpr ⟨top.1,le_rfl⟩
  have height := upperEdge_support ab _ mem
  exact (Overlay.upperHull_iff_graph_or_ray _).mpr (.inl ((Overlay.graph_roof (upperChain_increasing S) _).mpr
    ⟨top.1,top.2.antisymm (high ▸ height)⟩))

theorem outer_crossing_side {S T : Finset Point} {l r e p : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    (span : e.1 ∈ Ioo l.1 r.1) (eS : e ∈ upperHull S) (eT : e ∈ upperHull T) :
    (p ∈ upperClosure S → p ∉ upperClosure T → p.1 ∈ Icc l.1 r.1 → p.1 ≤ e.1) ∧
    (p ∈ upperClosure T → p ∉ upperClosure S → p.1 ∈ Icc l.1 r.1 → e.1 ≤ p.1) := by
  let t := edgeSlope l r
  have lsupp (q : Point) (hq : q ∈ S) : dual l t ≤ dual q t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ (Finset.mem_union_left T hq)))
  have rsupp (q : Point) (hq : q ∈ T) : dual r t ≤ dual q t :=
    (dual_eq_slope edge.2.2.1).symm.trans_le ((le_edgeHeight_iff _ _ _).mp
      (upperEdge_support edge _ (subset_upperClosure _ (Finset.mem_union_right S hq))))
  constructor
  · intro hp out pos
    have avoid := no_equality_in_protected_arc ls rt hp out lsupp rsupp
      ((uIcc_of_ge edge.2.2.1.le) ▸ pos) Subset.rfl eS eT
    rw [min_eq_right pos.1,max_eq_left pos.1] at avoid
    exact le_of_not_gt (fun past => avoid ⟨span.1,past⟩)
  · intro hp out pos
    have avoid := no_equality_in_protected_arc rt ls hp out rsupp lsupp
      ((uIcc_of_le edge.2.2.1.le) ▸ pos) Subset.rfl eT eS
    rw [min_eq_left pos.2,max_eq_right pos.2] at avoid
    exact le_of_not_gt (fun past => avoid ⟨past,span.2⟩)

/-- Classify a hidden input under a finite crossing bridge using the
actual outside neighbors of the two intersecting edges. Both boundary
points (the old contact and the source) are allowed in the conclusion. -/
theorem outside_covered_by_sources {S T : Finset Point} {l r a b c d e p : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    (span : e.1 ∈ Ioo l.1 r.1) (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (xa : e.1 ∈ Ioo a.1 b.1) (xb : e.1 ∈ Ioo c.1 d.1)
    (ya : e.2 = edgeHeight a b e.1) (yb : e.2 = edgeHeight c d e.1)
    (within : p.1 ∈ Icc l.1 r.1) :
    (p ∈ upperVertices S → p ∉ upperClosure T → p.1 ∈ Icc l.1 a.1) ∧
    (p ∈ upperVertices T → p ∉ upperClosure S → p.1 ∈ Icc d.1 r.1) := by
  have sides := outer_crossing_side (p := p) edge ls rt span (equality_at ab xa ya) (equality_at cd xb yb)
  constructor
  · intro pv out
    have before := sides.1 pv.1 out within
    exact ⟨within.1,le_of_not_gt (fun past => (before.trans_lt xa.2).not_ge (ab.2.2.2 p pv past))⟩
  · intro pv out
    have after := sides.2 pv.1 out within
    exact ⟨cd.2.2.2 p pv (xb.1.trans_le after),within.2⟩

end DCH.Merger
