module

public import DCH.Merger.RayProtection
import Mathlib.Tactic

/-! # Departures outside the saved bypass intervals

A jump can carry the current endpoint out of the ordinary path toward
its contact. A fixed column outside the final bridge and every saved
jump acts as a barrier, independent of the number of jumps executed.
-/

@[expose] public section
namespace DCH.Merger
open Set

namespace BypassTable

private theorem no_cross {P : Finset Key} (i : ℕ)
    (outside : ∀ k ∈ P, i ∉ Icc (min k.1 k.2) (max k.1 k.2)) (w : Window) (g : ℕ)
    (lower : Bool) (cur : if lower then w.atIndex < i else i < w.atIndex)
    (goal : if lower then g < i else i < g) (dir : Bool)
    (towards : if dir then w.atIndex < g else g < w.atIndex) :
    if lower then (w.move dir (lookup P w.atIndex dir)).atIndex < i
    else i < (w.move dir (lookup P w.atIndex dir)).atIndex := by
  cases found : lookup P w.atIndex dir with
  | none => cases lower <;> cases dir <;> simp_all [Window.move] <;> omega
  | some j =>
    have hm := (lookup_mem found).1
    have barrier := outside _ hm
    change ¬ (min w.atIndex j ≤ i ∧ i ≤ max w.atIndex j) at barrier
    have side : (i < w.atIndex ∧ i < j) ∨ (w.atIndex < i ∧ j < i) := by
      by_cases lo : min w.atIndex j ≤ i
      · have hi : max w.atIndex j < i := lt_of_not_ge (fun hi => barrier ⟨lo,hi⟩)
        exact .inr ⟨(le_max_left ..).trans_lt hi,(le_max_right ..).trans_lt hi⟩
      · exact .inl ⟨(lt_of_not_ge lo).trans_le (min_le_left ..),(lt_of_not_ge lo).trans_le (min_le_right ..)⟩
    cases lower <;> cases dir <;> simp_all [Window.move] <;> split_ifs <;> omega

/-- Every actual departure on one chain lies between its starting
candidate and its true contact, or in the closed interval of a jump
stored on that chain. -/
theorem departure_span_or_jump {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ p ∈ U, p.1 < z) (right : ∀ p ∈ V, z < p.1)
    (jumps : Bypasses) (axis : Bool) (P : Finset Key) (table : jumps axis = lookup P)
    {gi gj : ℕ} {slope : ℝ} (goal : BridgeContacts U V (A.node gi).point (B.node gj).point slope)
    {fuel : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
    {r : SearchResult} (run : bridgeLoop A B z jumps fuel st = some r) (i : ℕ) (moved : (axis,i) ∈ r.departures) :
    i ∈ uIcc (st.window axis).atIndex (if axis then gj else gi) ∨
    ∃ k ∈ P, i ∈ uIcc k.1 k.2 := by
  by_cases old : ∃ k ∈ P, i ∈ uIcc k.1 k.2
  · exact Or.inr old
  push Not at old
  apply Or.inl
  let g := if axis then gj else gi
  let start := (st.window axis).atIndex
  by_contra outside
  change i ∉ Icc (min start g) (max start g) at outside
  have barrier (d : Bool) (cur : if d then start < i else i < start)
      (target : if d then g < i else i < g) : False := by
    let property := fun x : ℕ => if d then x < i else i < x
    have safe := DirectedBypass.search_departures_invariant A B left right jumps axis goal valid
      (fun w => property w.atIndex) property cur (fun w current _ _ dir towards => ?_) run i moved
    · cases d <;> exact (lt_irrefl _ safe)
    · rw [table]
      exact ⟨no_cross i old w g d current target dir towards,current⟩
  by_cases below : i < min start g
  · exact barrier false (below.trans_le (min_le_left ..)) (below.trans_le (min_le_right ..))
  · have past : max start g < i := lt_of_not_ge (fun le => outside ⟨le_of_not_gt below,le⟩)
    exact barrier true ((le_max_left ..).trans_lt past) ((le_max_right ..).trans_lt past)
end BypassTable

/-- A locally outside source fixes strict local outsideness for every
strict vertex on the subarc to its contact. -/
theorem outer_vertices_to_contact {S T : Finset Point} {other src dst p : Point} {t : ℝ}
    (dstS : dst ∈ S) (otherT : other ∈ T) (srcS : src ∈ upperClosure S) (outside : src ∉ upperClosure T)
    (suppS : ∀ a ∈ S, dual dst t ≤ dual a t) (suppT : ∀ a ∈ T, dual other t ≤ dual a t)
    (span : src.1 ∈ uIcc other.1 dst.1) (pv : p ∈ upperVertices S) (within : p.1 ∈ uIcc src.1 dst.1) :
    p ∉ upperClosure T := by
  intro yes
  obtain ⟨v,vs,eq,above⟩ := protected_arc_above dstS otherT srcS outside suppS suppT span p yes within
  exact above.not_ge (upperVertex_top pv (eq ▸ vs))

/-- An old edge above a locally outside hidden input meeting the open
span of a new edge either lost an endpoint or is that same edge. -/
theorem prior_bridge_damaged {S T Z : Finset Point} {p l r : Point}
    (shrink : upperClosure Z ⊆ upperClosure (S ∪ T : Finset Point))
    (pv : p ∈ upperVertices S) (outside : p ∉ upperClosure T)
    (hidden : p ∉ upperVertices (S ∪ T : Finset Point))
    (finalEdge : Adjacent (upperVertices Z) l r) (span : p.1 ∈ Ioo l.1 r.1) :
    ∃ x y : Point, Adjacent (upperVertices (S ∪ T : Finset Point)) x y ∧ p.1 ∈ Ioo x.1 y.1 ∧
      ((x ∈ S ∧ x ∉ T ∧ y ∈ T ∧ y ∉ S) ∨ (x ∈ T ∧ x ∉ S ∧ y ∈ S ∧ y ∉ T)) ∧
      (x ∉ Z ∨ y ∉ Z ∨ (x,y) = (l,r)) := by
  obtain ⟨x,y,old,under,owners⟩ := hidden_outside_bridge pv outside hidden
  refine ⟨x,y,old,under,owners,?_⟩
  by_cases hx : x ∈ Z
  · by_cases hy : y ∈ Z
    · refine Or.inr (Or.inr ?_)
      by_contra diff
      rcases edges_ordered upperVertex_x_injective (adjacent_persists old shrink hx hy) finalEdge diff with h|h
      · exact under.2.not_ge (h.trans span.1.le)
      · exact span.2.not_ge (h.trans under.1.le)
    · exact Or.inr (Or.inl hy)
  · exact Or.inl hx

end DCH.Merger
