module

public import DCH.Merger.CrossingUnique
import Mathlib.Tactic

/-! # Protected inputs under a bridge meeting a vertical end ray -/

@[expose] public section
namespace DCH.Merger
open Set Overlay

private theorem roof_below_end {S : Finset Point} {a b p : Point}
    (ab : Adjacent (upperVertices S) a b) (within : p.1 ∈ Ioo a.1 b.1) (above : p ∉ upperClosure S) :
    let q : Point := (p.1,edgeHeight a b p.1)
    q ∈ upperHull S ∧ InnerSpan (UpperChain S) q.1 ∧ q.2 < p.2 := by
  let q : Point := (p.1,edgeHeight a b p.1)
  have col : q.1 ∈ Icc a.1 b.1 := ⟨within.1.le,within.2.le⟩
  have low := (mem_upperClosure_over_edge (p := q) ab col).mpr le_rfl
  have roofEq : q.2 = roof (UpperChain S) q.1 := by
    refine (closure_iff_roof.mp low).2.antisymm ?_
    have mem : (q.1,roof (UpperChain S) q.1) ∈ upperClosure S :=
      closure_iff_roof.mpr ⟨(closure_iff_roof.mp low).1,le_rfl⟩
    exact upperEdge_support ab _ mem
  exact ⟨(upperHull_iff_graph_or_ray _).mpr (.inl ((graph_roof (upperChain_increasing S) _).mpr
    ⟨(closure_iff_roof.mp low).1,roofEq⟩)),
    ⟨⟨a,mem_upperChain.mpr ab.1,within.1⟩,⟨b,mem_upperChain.mpr ab.2.1,within.2⟩⟩,
    lt_of_not_ge (fun h => above ((mem_upperClosure_over_edge (p := p) ab col).mpr h))⟩

private theorem crossing_column_outside {S T : Finset Point} {dst other q p : Point} {t : ℝ}
    (hs : dst ∈ S) (ht : other ∈ T) (pS : p ∈ upperClosure S) (outside : p ∉ upperClosure T)
    (suppS : ∀ v ∈ S, dual dst t ≤ dual v t) (suppT : ∀ v ∈ T, dual other t ≤ dual v t)
    (slab : p.1 ∈ uIcc other.1 dst.1) (qT : q ∈ upperClosure T) (qS : q ∈ upperHull S)
    (inner : InnerSpan (UpperChain S) q.1) : q.1 ∉ uIcc p.1 dst.1 := by
  intro bad
  obtain ⟨v,vs,eq,high⟩ := protected_arc_above hs ht pS outside suppS suppT slab q qT bad
  apply qS.2
  apply interior_iff_roof.mpr
  refine ⟨inner,high.trans_le ?_⟩
  rw [←eq]
  exact (closure_iff_roof.mp vs).2

/-- Left end of the right-hand chain. All old locally outside strict
vertices under the bridge belong to its two facing source intervals. -/
theorem left_ray_covered {S T : Finset Point} {l r a b c p : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    (span : c.1 ∈ Icc l.1 r.1) (ab : Adjacent (upperVertices S) a b) (inside : c.1 ∈ Ioo a.1 b.1)
    (ct : c ∈ T) (above : c ∉ upperClosure S) (first : ∀ w ∈ T, c.1 ≤ w.1)
    (within : p.1 ∈ Icc l.1 r.1) :
    (p ∈ upperVertices S → p ∉ upperClosure T → p.1 ∈ Icc l.1 a.1) ∧
    (p ∈ upperVertices T → p.1 ∈ Icc c.1 r.1) := by
  let q : Point := (c.1,edgeHeight a b c.1)
  obtain ⟨qS,inner,low⟩ := roof_below_end ab inside above
  have qT : q ∈ upperClosure T := ⟨c.2,low.le,subset_convexHull ℝ _ ct⟩
  let t := edgeSlope l r
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  have sup (w) (hw : w ∈ S ∪ T) : dual l t ≤ dual w t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hw))
  refine ⟨fun pv outside => ⟨within.1,?_⟩,fun pv => ⟨first _ (upperVertices_subset _ pv),within.2⟩⟩
  have side := crossing_column_outside ls rt pv.1 outside (fun w hw => sup w (Finset.mem_union_left T hw))
    (fun w hw => same ▸ sup w (Finset.mem_union_right S hw)) ((uIcc_of_ge edge.2.2.1.le) ▸ within)
    qT qS inner
  rw [uIcc_of_ge within.1] at side
  have pc : p.1 < c.1 := lt_of_not_ge (fun past => side ⟨span.1,past⟩)
  exact le_of_not_gt (fun past => (pc.trans inside.2).not_ge (ab.2.2.2 _ pv past))

/-- Right end of the left-hand chain. The source on the finite opposite
edge is its right endpoint. -/
theorem right_ray_covered {S T : Finset Point} {l r a b c p : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ltm : l ∈ T) (rs : r ∈ S)
    (span : c.1 ∈ Icc l.1 r.1) (ab : Adjacent (upperVertices S) a b) (inside : c.1 ∈ Ioo a.1 b.1)
    (ct : c ∈ T) (above : c ∉ upperClosure S) (last : ∀ w ∈ T, w.1 ≤ c.1)
    (within : p.1 ∈ Icc l.1 r.1) :
    (p ∈ upperVertices S → p ∉ upperClosure T → p.1 ∈ Icc b.1 r.1) ∧
    (p ∈ upperVertices T → p.1 ∈ Icc l.1 c.1) := by
  let q : Point := (c.1,edgeHeight a b c.1)
  obtain ⟨qS,inner,low⟩ := roof_below_end ab inside above
  have qT : q ∈ upperClosure T := ⟨c.2,low.le,subset_convexHull ℝ _ ct⟩
  let t := edgeSlope l r
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  have sup (w) (hw : w ∈ S ∪ T) : dual l t ≤ dual w t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hw))
  refine ⟨fun pv outside => ⟨?_,within.2⟩,fun pv => ⟨within.1,last _ (upperVertices_subset _ pv)⟩⟩
  have side := crossing_column_outside rs ltm pv.1 outside
    (fun w hw => same ▸ sup w (Finset.mem_union_left T hw)) (fun w hw => sup w (Finset.mem_union_right S hw))
    ((uIcc_of_le edge.2.2.1.le) ▸ within) qT qS inner
  rw [uIcc_of_le within.2] at side
  have cp : c.1 < p.1 := lt_of_not_ge (fun past => side ⟨past,span.2⟩)
  exact ab.2.2.2 _ pv (inside.1.trans cp)

end DCH.Merger
