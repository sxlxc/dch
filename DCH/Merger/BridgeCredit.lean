module

public import DCH.Merger.Search
public import DCH.Merger.Potential
public import DCH.Merger.Report
import Mathlib.Tactic

/-! # Exposure of vertices between bridge-search contacts

Within an arc where the opposing chain lies below the searched chain,
two visible bounding contacts certify visibility of every strict
intermediate input. This applies to the subarc walked back after a
bypass overshoots a new bridge contact on the unchanged chain.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

private theorem one_support {U : Finset Point} {x : Point} (hx : x ∈ upperVertices U) :
    ∃ s : ℝ, ∀ a ∈ U, dual x s ≤ dual a s := by
  obtain ⟨l,r,ord,h⟩ := upperVertex_exposed_interval hx
  obtain ⟨s,ls,sr⟩ := exists_between ord
  refine ⟨s,fun a ha => ?_⟩
  by_cases eq : a = x
  · rw [eq]
  · exact (h _ ⟨ls,sr⟩ _ ha eq).le

/-- Every support at a strict input vertex is recognized by its two
incident edges, including missing edges at the ends. -/
theorem Neighbors.Valid.tests_of_support {N : Neighbors} {A : Finset Point} (old : N.Valid A) (s : ℝ)
    (support : ∀ a ∈ A, dual N.point s ≤ dual a s) :
    N.aboveLeft s = false ∧ N.belowRight s = false := by
  constructor
  · cases he : N.prev with
    | none => simp [Neighbors.aboveLeft,he]
    | some x =>
      have adj := old.prev_ok
      rw [he] at adj
      have lim := (dual_le_left adj.2.2.1 s).mp (support _ (upperVertices_subset _ adj.1))
      simpa [Neighbors.aboveLeft,he] using lim
  · cases he : N.next with
    | none => simp [Neighbors.belowRight,he]
    | some x =>
      have adj := old.next_ok
      rw [he] at adj
      have lim := (dual_le_right adj.2.2.1 s).mp (support _ (upperVertices_subset _ adj.2.1))
      simpa [Neighbors.belowRight,he] using lim

/-- Replacing a vertex on the searched chain cannot reveal an old hidden
vertex whose two incident input links survive, with a fixed opposing hull. -/
theorem unchanged_neighbors_visibility {N : Neighbors} {A A' B : Finset Point}
    (old : N.Valid A) (new : N.Valid A') :
    N.point ∈ upperVertices (A ∪ B : Finset Point) ↔ N.point ∈ upperVertices (A' ∪ B : Finset Point) := by
  suffices transfer : ∀ {X Y : Finset Point}, N.Valid X → N.Valid Y →
      N.point ∈ upperVertices (X ∪ B : Finset Point) → N.point ∈ upperVertices (Y ∪ B : Finset Point) from
    ⟨transfer old new,transfer new old⟩
  intro X Y vx vy hp
  obtain ⟨lo,hi,lt,support⟩ := upperVertex_exposed_interval hp
  have extend (s : ℝ) (hs : s ∈ Ioo lo hi) (q : Point) (hq : q ∈ Y ∪ B) : dual N.point s ≤ dual q s := by
    have bound (q : Point) (hq : q ∈ X ∪ B) : dual N.point s ≤ dual q s := by
      by_cases eq : q = N.point
      · rw [eq]
      · exact (support s hs q hq eq).le
    rcases Finset.mem_union.mp hq with changed | same
    · have tests := vx.tests_of_support s (fun r hr => bound r (Finset.mem_union_left _ hr))
      exact vy.support_of_tests _ tests.1 tests.2 _ changed
    · exact bound _ (Finset.mem_union_right _ same)
  obtain ⟨s,ls,sh⟩ := exists_between lt
  obtain ⟨t,st,th⟩ := exists_between sh
  exact upperVertex_of_two_supports
    (subset_upperClosure _ (Finset.mem_union_left B (show N.point ∈ Y from upperVertices_subset _ vy.vertex)))
    st.ne (extend s ⟨ls,sh⟩) (extend t ⟨ls.trans st,th⟩)

/-- A protected arc of one chain reappears on the union hull between any
two of its visible contacts. Only partner inputs in the intervening slab
need to be checked against the original upper closure. -/
theorem exposed_arc {A B : Finset Point} {l p r : Point}
    (hl : l ∈ upperVertices (A ∪ B : Finset Point)) (hA : l ∈ A)
    (hr : r ∈ upperVertices (A ∪ B : Finset Point)) (hA' : r ∈ A)
    (hp : p ∈ upperVertices A) (lp : l.1 < p.1) (pr : p.1 < r.1)
    (above : ∀ b ∈ B, b.1 ∈ Icc l.1 r.1 → b ∈ upperClosure A) :
    p ∈ upperVertices (A ∪ B : Finset Point) := by
  let U := A ∪ B
  obtain ⟨s,sl⟩ := one_support hl
  obtain ⟨u,sr⟩ := one_support hr
  obtain ⟨lo,hi,ord,sp⟩ := upperVertex_exposed_interval hp
  have pU : p ∈ U := Finset.mem_union_left _ (upperVertices_subset _ hp)
  have support (t : ℝ) (st : t ∈ Ioo lo hi) (b : Point) (hb : b ∈ U) : dual p t ≤ dual b t := by
    have onA (a : Point) (ha : a ∈ A) : dual p t ≤ dual a t := by
      by_cases he : a = p
      · rw [he]
      · exact (sp t st a ha he).le
    rcases Finset.mem_union.mp hb with orig | other
    · exact onA b orig
    have bU : b ∈ U := Finset.mem_union_right _ other
    by_cases left : b.1 < l.1
    · have l₁ := onA l hA
      have l₂ := sl p pU
      have l₃ := sl b bU
      have order : t ≤ s := by
        by_contra! st
        unfold dual at *
        nlinarith [mul_pos (sub_pos.mpr lp) (sub_pos.mpr st)]
      unfold dual at *
      nlinarith [mul_nonneg (sub_nonneg.mpr left.le) (sub_nonneg.mpr order)]
    by_cases right : r.1 < b.1
    · have r₁ := onA r hA'
      have r₂ := sr p pU
      have r₃ := sr b bU
      have order : u ≤ t := by
        by_contra! st
        unfold dual at *
        nlinarith [mul_pos (sub_pos.mpr pr) (sub_pos.mpr st)]
      unfold dual at *
      nlinarith [mul_nonneg (sub_nonneg.mpr right.le) (sub_nonneg.mpr order)]
    exact dual_le_on_upperClosure onA b (above b other ⟨le_of_not_gt left,le_of_not_gt right⟩)
  obtain ⟨t,lt,th⟩ := exists_between ord
  obtain ⟨v,tv,vh⟩ := exists_between th
  exact upperVertex_of_two_supports (subset_upperClosure _ pU) tv.ne
    (support t ⟨lt,th⟩) (support v ⟨lt.trans tv,vh⟩)

/-- Local dominance of an old protected arc persists when the entire
opposite closure shrinks. This covers new replacement points as well. -/
theorem bypass_visible_after_shrink {A B B' : Finset Point} {l p r : Point}
    (shrinks : upperClosure B' ⊆ upperClosure B)
    (hl : l ∈ upperVertices (A ∪ B' : Finset Point)) (la : l ∈ A)
    (hr : r ∈ upperVertices (A ∪ B' : Finset Point)) (ra : r ∈ A)
    (hp : p ∈ upperVertices A) (lp : l.1 < p.1) (pr : p.1 < r.1)
    (outer : ∀ b ∈ upperClosure B, b.1 ∈ Icc l.1 r.1 → b ∈ upperClosure A) :
    p ∈ upperVertices (A ∪ B' : Finset Point) :=
  exposed_arc hl la hr ra hp lp pr (fun b hb => outer b (shrinks (subset_upperClosure _ hb)))

/-- The stable hidden-to-visible transition pays a unit for every previously
hidden input in a protected overshoot subarc. -/
theorem overshoot_credit {A B B' Q Q' : Finset Point} {l p r : Point} (csp : ℕ)
    (shrinks : upperClosure B' ⊆ upperClosure B)
    (hl : l ∈ upperVertices (A ∪ B' : Finset Point)) (la : l ∈ A)
    (hr : r ∈ upperVertices (A ∪ B' : Finset Point)) (ra : r ∈ A)
    (hp : p ∈ upperVertices A) (lp : l.1 < p.1) (pr : p.1 < r.1)
    (outer : ∀ b ∈ upperClosure B, b.1 ∈ Icc l.1 r.1 → b ∈ upperClosure A)
    (hidden : p ∉ upperVertices (A ∪ B : Finset Point)) (out : p ∉ interior (upperClosure B)) :
    (phase A B' Q' p).credit csp + 1 = (phase A B Q p).credit csp := by
  have vis := bypass_visible_after_shrink shrinks hl la hr ra hp lp pr outer
  have now : p ∉ interior (upperClosure B') := fun hi => out (interior_mono shrinks hi)
  have mem : p ∈ A := upperVertices_subset _ hp
  simp only [phase,mem,not_true_eq_false,↓reduceIte,out,now,hidden,vis,Phase.credit]

/-- On an old bridge a strict intermediate abscissa was hidden. If the
protected portion of its outer input chain now has visible bounding contacts,
the actual stable potential decreases by one for every such input. -/
theorem bridge_arc_credit {A B B' Q Q' : Finset Point} {x y l p r : Point} (csp : ℕ)
    (shrinks : upperClosure B' ⊆ upperClosure B)
    (old : Adjacent (upperVertices (A ∪ B : Finset Point)) x y)
    (protectedSpan : x.1 ≤ l.1 ∧ r.1 ≤ y.1)
    (hl : l ∈ upperVertices (A ∪ B' : Finset Point)) (la : l ∈ A)
    (hr : r ∈ upperVertices (A ∪ B' : Finset Point)) (ra : r ∈ A)
    (hp : p ∈ upperVertices A) (lp : l.1 < p.1) (pr : p.1 < r.1)
    (outer : ∀ b ∈ upperClosure B, b.1 ∈ Icc l.1 r.1 → b ∈ upperClosure A) :
    (phase A B' Q' p).credit csp + 1 = (phase A B Q p).credit csp := by
  apply overshoot_credit csp shrinks hl la hr ra hp lp pr outer
  · exact fun vis => (pr.trans_le protectedSpan.2).not_ge
      (old.2.2.2 p vis (protectedSpan.1.trans_lt lp))
  · intro inside
    obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
    have lt : p.2 < p.2+ε/2 := by linarith
    have above : (p.1,p.2+ε/2) ∈ upperClosure B := hb (by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      simp [abs_of_pos he,he])
    exact lt.not_ge (upperVertex_top hp (outer _ above ⟨lp.le,pr.le⟩))

end DCH.Merger
