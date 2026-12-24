module

public import DCH.Merger.OutsideDepartures
import Mathlib.Tactic

/-! # The newly outside credit and old damaged edges on the ordinary arc -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

/-- Distinct input colors in general position have no input vertex
on the opposite upper boundary, including its vertical end rays. -/
theorem no_partner_boundary {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point))
    {p : Point} (input : p ∈ S) (distinct : p ∉ T) : p ∉ upperHull T := by
  intro boundary
  have unionMem : p ∈ S ∪ T := Finset.mem_union_left T input
  have unequal (v) (hv : v ∈ T) : v.1 ≠ p.1 := fun eq =>
    distinct (gp.columns (Finset.mem_union_right S hv) unionMem eq ▸ hv)
  rcases (upperHull_iff_graph_or_ray _).mp boundary with finite | side
  · obtain ⟨e,he,on⟩ := finite
    obtain ⟨vl,shape⟩ := edge_shape (upperChain_increasing T) he
    have lt := upperVertices_subset _ (mem_upperChain.mp vl)
    rcases shape with flat | shape
    · have col := on.1
      rw [←flat] at col
      exact unequal _ lt (col.1.antisymm col.2)
    · have rmem : e.r ∈ UpperChain T := List.mem_toFinset.mp shape.2.1
      have rt := upperVertices_subset _ (mem_upperChain.mp rmem)
      let line := joinLine e.l e.r
      have pt : OnLine line p := by
        have height := on.2
        unfold OnLine line joinLine dual
        unfold edgeHeight at height
        linarith
      rcases gp.triples line e.l (Finset.mem_union_right S lt) e.r (Finset.mem_union_right S rt) p unionMem
        (onLine_join_left ..) (onLine_join_right shape.2.2.1.ne) pt with eq | eq | eq
      · exact shape.2.2.1.ne (congrArg Prod.fst eq)
      · exact distinct (eq ▸ lt)
      · exact distinct (eq ▸ rt)
  · obtain ⟨⟨⟨l,hl,leq⟩,⟨r,hr,req⟩⟩,no,_⟩ := side
    exact no ⟨⟨l,hl,lt_of_le_of_ne leq (unequal _ (upperVertices_subset _ (mem_upperChain.mp hl)))⟩,
      r,hr,lt_of_le_of_ne req (Ne.symm (unequal _ (upperVertices_subset _ (mem_upperChain.mp hr))))⟩

theorem credit_of_surfacing {S T S' T' : Finset Point} (oldSel newSel : Finset Point) (csp : ℕ)
    {p : Point} (old : p ∈ S) (new : p ∈ S') (before : p ∈ interior (upperClosure T))
    (after : p ∉ upperClosure T') : (phase S' T' newSel p).credit csp + 1 ≤ (phase S T oldSel p).credit csp := by
  have out : p ∉ interior (upperClosure T') := fun h => after (interior_subset h)
  simp [phase,old,new,before,out]
  split_ifs <;> simp [Phase.credit]

/-- A surviving departure in the ordinary open span under a new bridge
releases the surfacing credit or lies under the old mixed bridge whose
endpoint or equality partner must be processed. -/
theorem ordinary_arc_charge {S T S' T' : Finset Point} (oldSel newSel : Finset Point) (csp : ℕ)
    (gp : GeneralPosition (S ∪ T : Finset Point)) {p l r : Point}
    (pv : p ∈ upperVertices S) (distinct : p ∉ T) (new : p ∈ S') (outside : p ∉ upperClosure T')
    (shrink : upperClosure (S' ∪ T' : Finset Point) ⊆ upperClosure (S ∪ T : Finset Point))
    (finalEdge : Adjacent (upperVertices (S' ∪ T' : Finset Point)) l r) (span : p.1 ∈ Ioo l.1 r.1) :
    (phase S' T' newSel p).credit csp + 1 ≤ (phase S T oldSel p).credit csp ∨
      (p ∉ upperClosure T ∧ ∃ x y : Point,
        Adjacent (upperVertices (S ∪ T : Finset Point)) x y ∧ p.1 ∈ Ioo x.1 y.1 ∧
        ((x ∈ S ∧ x ∉ T ∧ y ∈ T ∧ y ∉ S) ∨ (x ∈ T ∧ x ∉ S ∧ y ∈ S ∧ y ∉ T)) ∧
        (x ∉ S' ∪ T' ∨ y ∉ S' ∪ T' ∨ (x,y) = (l,r))) := by
  have old := upperVertices_subset _ pv
  by_cases inner : p ∈ interior (upperClosure T)
  · exact .inl (credit_of_surfacing oldSel newSel csp old new inner outside)
  have out : p ∉ upperClosure T := fun h => no_partner_boundary gp old distinct
    ⟨subset_closure h,inner⟩
  have hidden : p ∉ upperVertices (S ∪ T : Finset Point) := by
    intro visible
    exact span.2.not_ge (finalEdge.2.2.2 _ (upperVertex_persists shrink visible
      (Finset.mem_union_left T' new)) span.1)
  exact .inr ⟨out,prior_bridge_damaged shrink pv out hidden finalEdge span⟩

end DCH.Merger
