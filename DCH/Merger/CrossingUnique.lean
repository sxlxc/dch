module

public import DCH.Merger.RemoveBypasses
import Mathlib.Tactic

/-! # Uniqueness of transverse crossings under one mixed edge

On either side of the equality the two roofs have a strict order up
to their respective contacts. This identifies the equality partner
of an old bridge used in the bypass table.
-/

@[expose] public section
namespace DCH.Merger
open Set Overlay

private theorem not_frontier_below {S : Finset Point} {e v : Point}
    (domain : InnerSpan (UpperChain S) e.1) (inside : v ∈ upperClosure S)
    (eq : v.1 = e.1) (above : e.2 < v.2) : e ∉ upperHull S := by
  intro front
  apply front.2
  refine interior_iff_roof.mpr ⟨domain,above.trans_le ?_⟩
  rw [←eq]
  exact (closure_iff_roof.mp inside).2

/-- Given the contact colors, any inner-domain equality in the open
bridge span coincides with its transverse finite crossing. -/
theorem transverse_unique_under_bridge {S T : Finset Point} {l r a b c d e q : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    (span : e.1 ∈ Ioo l.1 r.1) (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (xa : e.1 ∈ Ioo a.1 b.1) (xb : e.1 ∈ Ioo c.1 d.1)
    (ya : e.2 = edgeHeight a b e.1) (yb : e.2 = edgeHeight c d e.1)
    (slope : edgeSlope a b < edgeSlope c d) (qS : q ∈ upperHull S) (qT : q ∈ upperHull T)
    (innerS : InnerSpan (UpperChain S) q.1) (innerT : InnerSpan (UpperChain T) q.1)
    (slab : q.1 ∈ Icc l.1 r.1) : q = e := by
  have top {X : Finset Point} (front : q ∈ upperHull X) (inner : InnerSpan (UpperChain X) q.1) :
      q.2 = roof (UpperChain X) q.1 := by
    have closed := (isClosed_upperClosure X).closure_eq ▸ front.1
    apply (closure_iff_roof.mp closed).2.antisymm
    exact le_of_not_gt (fun lower => front.2 (interior_iff_roof.mpr ⟨inner,lower⟩))
  have qsc : q ∈ upperClosure S := (isClosed_upperClosure S).closure_eq ▸ qS.1
  have qtc : q ∈ upperClosure T := (isClosed_upperClosure T).closure_eq ▸ qT.1
  let t := edgeSlope l r
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  have sup (p) (hp : p ∈ S ∪ T) : dual l t ≤ dual p t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hp))
  have lsupp (p) (hp : p ∈ S) := sup p (Finset.mem_union_left T hp)
  have rsupp (p) (hp : p ∈ T) : dual r t ≤ dual p t := same ▸ sup p (Finset.mem_union_right S hp)
  have ltSide : ¬ q.1 < e.1 := by
    intro before
    let u := max (max a.1 c.1) q.1
    have ue : u < e.1 := max_lt (max_lt xa.1 xb.1) before
    let p : Point := (u,edgeHeight a b u)
    have pv : p ∈ upperClosure S := (mem_upperClosure_over_edge ab
      ⟨(le_max_left ..).trans (le_max_left _ _),ue.le.trans xa.2.le⟩).mpr le_rfl
    have outside : p ∉ upperClosure T := by
      intro yes
      have H := upperEdge_support cd p yes
      change edgeHeight a b u ≤ edgeHeight c d u at H
      unfold edgeHeight at H ya yb
      nlinarith [mul_pos (sub_pos.mpr ue) (sub_pos.mpr slope)]
    have pq : q.1 ≤ p.1 := le_max_right ..
    have pp : p.1 ∈ uIcc r.1 l.1 := (uIcc_of_ge edge.2.2.1.le) ▸ ⟨slab.1.trans pq,ue.le.trans span.2.le⟩
    obtain ⟨v,vs,eq,above⟩ := protected_arc_above ls rt pv outside lsupp rsupp pp q qtc
      ((uIcc_of_ge (slab.1.trans pq)) ▸ ⟨slab.1,pq⟩)
    exact not_frontier_below innerS vs eq above qS
  have gtSide : ¬ e.1 < q.1 := by
    intro after
    let u := min (min b.1 d.1) q.1
    have eu : e.1 < u := lt_min (lt_min xa.2 xb.2) after
    let p : Point := (u,edgeHeight c d u)
    have pv : p ∈ upperClosure T := (mem_upperClosure_over_edge cd
      ⟨xb.1.le.trans eu.le,(min_le_left _ _).trans (min_le_right ..)⟩).mpr le_rfl
    have outside : p ∉ upperClosure S := by
      intro yes
      have H := upperEdge_support ab p yes
      change edgeHeight c d u ≤ edgeHeight a b u at H
      unfold edgeHeight at H ya yb
      nlinarith [mul_pos (sub_pos.mpr eu) (sub_pos.mpr slope)]
    have pq : p.1 ≤ q.1 := min_le_right ..
    have pp : p.1 ∈ uIcc l.1 r.1 := (uIcc_of_le edge.2.2.1.le) ▸ ⟨span.1.le.trans eu.le,pq.trans slab.2⟩
    obtain ⟨v,vs,eq,above⟩ := protected_arc_above rt ls pv outside rsupp lsupp pp q qsc
      ((uIcc_of_le (pq.trans slab.2)) ▸ ⟨pq,slab.2⟩)
    exact not_frontier_below innerT vs eq above qT
  have col : q.1 = e.1 := (le_of_not_gt gtSide).antisymm (le_of_not_gt ltSide)
  have ec := (mem_upperClosure_over_edge ab ⟨xa.1.le,xa.2.le⟩).mpr ya.le
  have qe : q.2 ≤ e.2 := by simpa only [col,←ya] using upperEdge_support ab q qsc
  exact Prod.ext col (qe.antisymm (by rw [top qS innerS,col]; exact (closure_iff_roof.mp ec).2))

end DCH.Merger
