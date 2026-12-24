module

public import DCH.Merger.TransverseBridge
import Mathlib.Tactic

/-! # A mixed union edge above a vertical end-ray crossing

Use a half-open column interval to assign a contact at a union vertex to
the correct incident edge. If an opposite chain ends strictly above the
finite roof, the adjoining edge toward the exterior must change input side.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

theorem union_edge_at_column {U : Finset Point} {x : ℝ} (leftSide : Bool)
    (left : ∃ p ∈ upperVertices U, if leftSide then p.1 < x else p.1 ≤ x)
    (right : ∃ p ∈ upperVertices U, if leftSide then x ≤ p.1 else x < p.1) :
    ∃! h : Point × Point, Adjacent (upperVertices U) h.1 h.2 ∧
      (if leftSide then h.1.1 < x ∧ x ≤ h.2.1 else h.1.1 ≤ x ∧ x < h.2.1) := by
  let L := (vertexFinset U).filter (fun p => if leftSide then p.1 < x else p.1 ≤ x)
  let R := (vertexFinset U).filter (fun p => if leftSide then x ≤ p.1 else x < p.1)
  obtain ⟨p,hp,px⟩ := left
  obtain ⟨q,hq,qx⟩ := right
  obtain ⟨l,lm,lmax⟩ := L.exists_max_image Prod.fst ⟨p,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hp,px⟩⟩
  obtain ⟨r,rm,rmin⟩ := R.exists_min_image Prod.fst ⟨q,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hq,qx⟩⟩
  obtain ⟨lv,lo⟩ := Finset.mem_filter.mp lm
  obtain ⟨rv,hi⟩ := Finset.mem_filter.mp rm
  have ord : l.1 < r.1 := by cases leftSide <;> simp_all
                             all_goals grind
  have adj : Adjacent (upperVertices U) l r := by
    refine ⟨mem_vertexFinset.mp lv,mem_vertexFinset.mp rv,ord,?_⟩
    intro w hw lw
    by_cases side : if leftSide then w.1 < x else w.1 ≤ x
    · exact (lw.not_ge (lmax _ (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hw,side⟩))).elim
    · apply rmin _ (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hw,?_⟩)
      cases leftSide <;> simp_all
  refine ⟨(l,r),⟨adj,?_⟩,?_⟩
  · cases leftSide <;> simp_all
  · rintro ⟨a,b⟩ ⟨ab,within⟩
    by_contra different
    have order := edges_ordered upperVertex_x_injective ab adj different
    cases leftSide <;> simp_all <;> grind

theorem vertex_span_of_inputs {U : Finset Point} {a b : Point} (ha : a ∈ U) (hb : b ∈ U) :
    (∃ l ∈ upperVertices U, l.1 ≤ a.1) ∧ ∃ r ∈ upperVertices U, b.1 ≤ r.1 := by
  obtain ⟨p,pv,px⟩ := (closure_iff_roof.mp (subset_upperClosure U ha)).1.1
  obtain ⟨q,qv,qx⟩ := (closure_iff_roof.mp (subset_upperClosure U hb)).1.2
  exact ⟨⟨p,mem_upperChain.mp pv,px⟩,q,mem_upperChain.mp qv,qx⟩

/-- A vertical left endpoint of B strictly above A with A extending to its
left determines a unique incoming mixed edge. The half-open span includes
the case that the B endpoint itself is the new union contact. -/
theorem left_end_crossing_bridge {A B : Finset Point} {b : Point} (hb : b ∈ B)
    (first : ∀ p ∈ B, b.1 ≤ p.1) (extend : ∃ a ∈ A, a.1 < b.1) (above : b ∉ upperClosure A) :
    ∃! h : Point × Point, Adjacent (upperVertices (A ∪ B : Finset Point)) h.1 h.2 ∧
      h.1.1 < b.1 ∧ b.1 ≤ h.2.1 ∧ h.1 ∈ A ∧ h.1 ∉ B ∧ h.2 ∈ B ∧ h.2 ∉ A := by
  obtain ⟨a,ha,ab⟩ := extend
  obtain ⟨⟨l,lv,la⟩,r,rv,br⟩ := vertex_span_of_inputs (Finset.mem_union_left B ha) (Finset.mem_union_right A hb)
  obtain ⟨⟨x,y⟩,⟨edge,span⟩,unique⟩ := union_edge_at_column true (x := b.1) ⟨l,lv,la.trans_lt ab⟩ ⟨r,rv,br⟩
  have xx : x.1 < b.1 := span.1
  have yy : b.1 ≤ y.1 := span.2
  have xb : x ∉ B := fun h => xx.not_ge (first _ h)
  have xa := (Finset.mem_union.mp (show x ∈ A ∪ B from upperVertices_subset _ edge.1)).resolve_right xb
  have ya : y ∉ A := fun h => above (below_chord_mem xa h edge.2.2.1 ⟨xx.le,yy⟩
    (upperEdge_support edge _ (subset_upperClosure _ (Finset.mem_union_right A hb))))
  have yb := (Finset.mem_union.mp (show y ∈ A ∪ B from upperVertices_subset _ edge.2.1)).resolve_left ya
  exact ⟨(x,y),⟨edge,xx,yy,xa,xb,yb,ya⟩,fun h facts => unique h ⟨facts.1,facts.2.1,facts.2.2.1⟩⟩

/-- The right endpoint case uses the unique outgoing edge of the column. -/
theorem right_end_crossing_bridge {A B : Finset Point} {b : Point} (hb : b ∈ B)
    (last : ∀ p ∈ B, p.1 ≤ b.1) (extend : ∃ a ∈ A, b.1 < a.1) (above : b ∉ upperClosure A) :
    ∃! h : Point × Point, Adjacent (upperVertices (A ∪ B : Finset Point)) h.1 h.2 ∧
      h.1.1 ≤ b.1 ∧ b.1 < h.2.1 ∧ h.1 ∈ B ∧ h.1 ∉ A ∧ h.2 ∈ A ∧ h.2 ∉ B := by
  obtain ⟨a,ha,ba⟩ := extend
  obtain ⟨⟨l,lv,lb⟩,r,rv,ar⟩ := vertex_span_of_inputs (Finset.mem_union_right A hb) (Finset.mem_union_left B ha)
  obtain ⟨⟨x,y⟩,⟨edge,span⟩,unique⟩ := union_edge_at_column false (x := b.1) ⟨l,lv,lb⟩ ⟨r,rv,ba.trans_le ar⟩
  have xx : x.1 ≤ b.1 := span.1
  have yy : b.1 < y.1 := span.2
  have yb : y ∉ B := fun h => yy.not_ge (last _ h)
  have ya := (Finset.mem_union.mp (show y ∈ A ∪ B from upperVertices_subset _ edge.2.1)).resolve_right yb
  have xa : x ∉ A := fun h => above (below_chord_mem h ya edge.2.2.1 ⟨xx,yy.le⟩
    (upperEdge_support edge _ (subset_upperClosure _ (Finset.mem_union_right A hb))))
  have xb := (Finset.mem_union.mp (show x ∈ A ∪ B from upperVertices_subset _ edge.1)).resolve_left xa
  exact ⟨(x,y),⟨edge,xx,yy,xb,xa,ya,yb⟩,fun h facts => unique h ⟨facts.1,facts.2.1,facts.2.2.1⟩⟩

end DCH.Merger
