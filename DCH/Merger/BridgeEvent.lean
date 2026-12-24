module

public import DCH.Merger.DepartureCredit
import Mathlib.Tactic

/-! # Classifying geometric bridge events and their saved source arcs

The finite-edge, left-ray, right-ray and virtual-gap cases share their
contact ordering and source-coverage conclusions. Colors are ordered
by which one owns the left union contact.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

inductive BridgeEvent (S T : Finset Point) (l r a b : Point) : Prop where
  | transverse (u v e : Point)
      (ab : Adjacent (upperVertices S) a u) (cd : Adjacent (upperVertices T) v b)
      (xa : e.1 ∈ Ioo a.1 u.1) (xb : e.1 ∈ Ioo v.1 b.1)
      (ya : e.2 = edgeHeight a u e.1) (yb : e.2 = edgeHeight v b e.1)
      (order : edgeSlope a u < edgeSlope v b) (span : e.1 ∈ Ioo l.1 r.1)
  | leftRay (u : Point) (au : Adjacent (upperVertices S) a u) (inside : b.1 ∈ Ioo a.1 u.1)
      (bv : b ∈ upperVertices T) (above : b ∉ upperClosure S) (first : ∀ p ∈ T, b.1 ≤ p.1)
      (span : l.1 < b.1 ∧ b.1 ≤ r.1)
  | rightRay (v : Point) (vb : Adjacent (upperVertices T) v b) (inside : a.1 ∈ Ioo v.1 b.1)
      (av : a ∈ upperVertices S) (above : a ∉ upperClosure T) (last : ∀ p ∈ S, p.1 ≤ a.1)
      (span : l.1 ≤ a.1 ∧ a.1 < r.1)
  | gap (av : a ∈ upperVertices S) (bv : b ∈ upperVertices T)
      (apart : a.1 < b.1) (last : ∀ p ∈ S, p.1 ≤ a.1) (first : ∀ p ∈ T, b.1 ≤ p.1)

namespace BridgeEvent
variable {S T : Finset Point} {l r a b : Point}

private theorem outside_domain {U : Finset Point} {p : Point}
    (h : (∀ u ∈ U, p.1 < u.1) ∨ (∀ u ∈ U, u.1 < p.1)) : p ∉ upperClosure U := by
  intro mem
  obtain ⟨⟨x,hx,px⟩,y,hy,py⟩ := (closure_iff_roof.mp mem).1
  rcases h with first | last
  · exact (first x (upperVertices_subset _ (mem_upperChain.mp hx))).not_ge px
  · exact (last y (upperVertices_subset _ (mem_upperChain.mp hy))).not_ge py

theorem sources (data : BridgeEvent S T l r a b)
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T) :
    a ∈ upperVertices S ∧ b ∈ upperVertices T ∧ l.1 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ r.1 ∧
      a ∉ upperClosure T ∧ b ∉ upperClosure S := by
  have lv := upperVertex_persists (upperClosure_mono
    (show (↑S : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_left)) edge.1 ls
  have rv := upperVertex_persists (upperClosure_mono
    (show (↑T : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_right)) edge.2.1 rt
  cases data with
  | transverse u v e au vb xa xb ya yb order span =>
    obtain ⟨l',r',_,_,_,_,_,aOut,bOut⟩ := transverse_sources au vb xa xb ya yb order
    exact ⟨au.1,vb.2.1,le_of_not_gt (fun past => (span.1.trans xa.2).not_ge (au.2.2.2 l lv past)),
      xa.1.trans xb.2,vb.2.2.2 r rv (xb.1.trans span.2),aOut,bOut⟩
  | leftRay u au inside bv above first span =>
    exact ⟨au.1,bv,le_of_not_gt (fun past => (span.1.trans inside.2).not_ge (au.2.2.2 l lv past)),
      inside.1,span.2,outside_domain (.inl (fun p hp => inside.1.trans_le (first p hp))),above⟩
  | rightRay v vb inside av above last span =>
    exact ⟨av,vb.2.1,span.1,inside.2,vb.2.2.2 r rv (inside.1.trans span.2),above,
      outside_domain (.inr (fun p hp => (last p hp).trans_lt inside.2))⟩
  | gap av bv apart last first =>
    exact ⟨av,bv,last l ls,apart,first r rt,
      outside_domain (.inl (fun p hp => apart.trans_le (first p hp))),
      outside_domain (.inr (fun p hp => (last p hp).trans_lt apart))⟩

theorem covers (data : BridgeEvent S T l r a b)
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    {p : Point} (span : p.1 ∈ Icc l.1 r.1) :
    (p ∈ upperVertices S → p ∉ upperClosure T → p.1 ∈ Icc l.1 a.1) ∧
    (p ∈ upperVertices T → p ∉ upperClosure S → p.1 ∈ Icc b.1 r.1) := by
  cases data with
  | transverse u v e au vb xa xb ya yb _ eq =>
    exact outside_covered_by_sources edge ls rt eq au vb xa xb ya yb span
  | leftRay u au inside bv above first eq =>
    have arc := left_ray_covered edge ls rt ⟨eq.1.le,eq.2⟩ au inside (upperVertices_subset _ bv) above first span
    exact ⟨arc.1,fun h _ => arc.2 h⟩
  | rightRay v vb inside av above last eq =>
    have reverse : Adjacent (upperVertices (T ∪ S : Finset Point)) l r := by rwa [Finset.union_comm]
    have arc := right_ray_covered reverse ls rt ⟨eq.1,eq.2.le⟩ vb inside (upperVertices_subset _ av) above last span
    exact ⟨fun h _ => arc.2 h,arc.1⟩
  | gap _ _ _ last first =>
    exact ⟨fun h _ => ⟨span.1,last p (upperVertices_subset _ h)⟩,
      fun h _ => ⟨first p (upperVertices_subset _ h),span.2⟩⟩

theorem arc_outside (data : BridgeEvent S T l r a b)
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    {p : Point} :
    (p ∈ upperVertices S → p.1 ∈ Icc l.1 a.1 → p ∉ upperClosure T) ∧
    (p ∈ upperVertices T → p.1 ∈ Icc b.1 r.1 → p ∉ upperClosure S) := by
  obtain ⟨av,bv,la,ab,br,ao,bo⟩ := data.sources edge ls rt
  let t := edgeSlope l r
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  have sl (q) (hq : q ∈ S) : dual l t ≤ dual q t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ (Finset.mem_union_left T hq)))
  have sr (q) (hq : q ∈ T) : dual r t ≤ dual q t := same ▸
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ (Finset.mem_union_right S hq)))
  refine ⟨fun pv x => outer_vertices_to_contact ls rt av.1 ao sl sr ?_ pv ((uIcc_of_ge la) ▸ x),
    fun pv x => outer_vertices_to_contact rt ls bv.1 bo sr sl ?_ pv ((uIcc_of_le br) ▸ x)⟩
  · exact (uIcc_of_ge edge.2.2.1.le) ▸ ⟨la,ab.le.trans br⟩
  · exact (uIcc_of_le edge.2.2.1.le) ▸ ⟨la.trans ab.le,br⟩

end BridgeEvent
end DCH.Merger
