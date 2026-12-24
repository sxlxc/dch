module

public import DCH.Merger.Direction
import Mathlib.Tactic

/-! # Counting bridge-search departures over one replacement -/

@[expose] public section

namespace DCH.Merger

open Set

/-- Two distinct edges in an ordered vertex chain have disjoint open spans,
including when they share one endpoint. -/
theorem edges_ordered {C : Set Point} (hu : InjOn Prod.fst C)
    {a b c d : Point} (hab : Adjacent C a b) (hcd : Adjacent C c d)
    (hne : (a,b) ≠ (c,d)) : b.1 ≤ c.1 ∨ d.1 ≤ a.1 := by
  rcases lt_trichotomy a.1 c.1 with h | he | h
  · exact .inl (hab.2.2.2 c hcd.1 h)
  · have he₁ := hu hab.1 hcd.1 he
    subst c
    have hbd := hab.2.2.2 d hcd.2.1 hcd.2.2.1
    have hdb := hcd.2.2.2 b hab.2.1 hab.2.2.1
    exact (hne (congrArg (Prod.mk a) (hu hab.2.1 hcd.2.1 (hbd.antisymm hdb)))).elim
  · exact .inr (hcd.2.2.2 a hab.1 h)

/-- A search is indexed by its final directed edge, so reexamining the same
bridge does not count as a fresh search. The departed list contains one
input identity for each endpoint move, and the optional bypass is the first
directed jump actually used during the run. -/
structure BridgeRuns where
  edges : Finset (Point × Point)
  firstBypass : Point × Point → Option (Point × Point)
  departed : Point × Point → List Point

/-- Assumptions on completed traces for the multiplicity argument. The first
jump departs strictly inside its span. Ordinary runs stay in the closed span.
The same input can be departed from at most once per run. -/
structure BridgeRuns.Valid (runs : BridgeRuns) (C : Set Point) (bypasses : Finset (Point × Point)) : Prop where
  vertices : InjOn Prod.fst C
  edge : ∀ e ∈ runs.edges, Adjacent C e.1 e.2
  once : ∀ e ∈ runs.edges, (runs.departed e).Nodup
  jump : ∀ e ∈ runs.edges, ∀ b, runs.firstBypass e = some b →
    b ∈ bypasses ∧ b.1.1 ∈ Ioo e.1.1 e.2.1
  ordinary : ∀ e ∈ runs.edges, runs.firstBypass e = none →
    ∀ q ∈ runs.departed e, q.1 ∈ Icc e.1.1 e.2.1

theorem closed_spans_at_most_two {E : Finset (Point × Point)} {C : Set Point}
    (hu : InjOn Prod.fst C) (hE : ∀ e ∈ E, Adjacent C e.1 e.2) (x : ℝ) :
    (E.filter (fun e => x ∈ Icc e.1.1 e.2.1)).card ≤ 2 := by
  classical
  let left := E.filter fun e => e.1.1 ≤ x ∧ x < e.2.1
  let right := E.filter fun e => e.2.1 = x
  have hL : left.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha,has⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hbs⟩ := Finset.mem_filter.mp hb
    by_contra hn
    rcases edges_ordered hu (hE _ ha) (hE _ hb) hn with h | h
    · exact has.2.not_ge (h.trans hbs.1)
    · exact hbs.2.not_ge (h.trans has.1)
  have hR : right.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha,hae⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hbe⟩ := Finset.mem_filter.mp hb
    by_contra hn
    rcases edges_ordered hu (hE _ ha) (hE _ hb) hn with h | h
    · exact (hE _ hb).2.2.1.not_ge ((hbe.trans hae.symm).le.trans h)
    · exact (hE _ ha).2.2.1.not_ge ((hae.trans hbe.symm).le.trans h)
  have hsub : E.filter (fun e => x ∈ Icc e.1.1 e.2.1) ⊆ left ∪ right := by
    intro e he
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
    rcases eq_or_lt_of_le hs.2 with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,h.symm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hs.1,h⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hL hR))

/-- The number of exceptional runs and the total multiplicity of one moved-from
input. The second left-hand side counts actual departures, including repeated
departures should such an input occur twice in a list. -/
theorem bridgeMoveMultiplicity {runs : BridgeRuns} {C : Set Point} {P : Finset (Point × Point)}
    (h : runs.Valid C P) (q : Point) :
    (runs.edges.filter (fun e => (runs.firstBypass e).isSome)).card ≤ P.card ∧
    ∑ e ∈ runs.edges, (runs.departed e).count q ≤ P.card + 2 := by
  classical
  let E := runs.edges.filter (fun e => (runs.firstBypass e).isSome)
  let first := fun e => (runs.firstBypass e).getD default
  have valid e (he : e ∈ E) : first e ∈ P ∧ (first e).1.1 ∈ Ioo e.1.1 e.2.1 := by
    obtain ⟨hem,hs⟩ := Finset.mem_filter.mp he
    cases hb : runs.firstBypass e with
    | none => simp [hb] at hs
    | some b => simpa [first,hb] using h.jump e hem b hb
  have hE : E.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn first (fun e he => (valid e he).1)
    intro a ha b hb heq
    by_contra hn
    have ha' := (valid _ ha).2
    have hb' := (valid _ hb).2
    rw [heq] at ha'
    rcases edges_ordered h.vertices (h.edge a (Finset.mem_filter.mp ha).1)
      (h.edge b (Finset.mem_filter.mp hb).1) hn with hab | hba
    · exact ha'.2.not_ge (hab.trans hb'.1.le)
    · exact hb'.2.not_ge (hba.trans ha'.1.le)
  refine ⟨hE, ?_⟩
  let hits := runs.edges.filter fun e => q ∈ runs.departed e
  let spans := runs.edges.filter fun e => q.1 ∈ Icc e.1.1 e.2.1
  have hsum : ∑ e ∈ runs.edges, (runs.departed e).count q = hits.card := by
    rw [show hits.card = _ from Finset.card_filter _ _]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hm : q ∈ runs.departed e
    · simp [hm,(List.count_eq_one_of_mem (h.once _ he) hm)]
    · simp [hm, List.count_eq_zero_of_not_mem hm]
  have hsub : hits ⊆ E ∪ spans := by
    intro e he
    obtain ⟨he,hm⟩ := Finset.mem_filter.mp he
    cases hb : runs.firstBypass e with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,h.ordinary _ he hb _ hm⟩)
    | some b => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,by simp [hb]⟩)
  rw [hsum]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add hE (closed_spans_at_most_two h.vertices h.edge q.1)))

end DCH.Merger
