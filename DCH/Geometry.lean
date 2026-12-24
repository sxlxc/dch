module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finset.DenselyOrdered
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic

/-! # Planar upper hulls and point–line duality

The upper closure in §3 of Jacob–Brodal is the downward extension of the
ordinary convex hull. Its extreme points exclude inputs in the interior of
a straight edge and inputs below the top of a vertical column.
-/

@[expose] public section

namespace DCH

open Set

abbrev Point := ℝ × ℝ

/-- The closed region below the convex hull, including the two end rays. -/
def upperClosure (S : Set Point) : Set Point :=
  {p | ∃ z : ℝ, p.2 ≤ z ∧ (p.1, z) ∈ convexHull ℝ S}

/-- The full geometric upper hull, including its edges and end rays. -/
def upperHull (S : Set Point) : Set Point := frontier (upperClosure S)

/-- The paper's strict upper vertices. -/
def upperVertices (S : Set Point) : Set Point :=
  (upperClosure S).extremePoints ℝ

theorem convexHull_subset_upperClosure (S : Set Point) :
    convexHull ℝ S ⊆ upperClosure S := fun p hp => ⟨p.2, le_rfl, hp⟩

theorem subset_upperClosure (S : Set Point) :
    S ⊆ upperClosure S := (subset_convexHull ℝ S).trans (convexHull_subset_upperClosure S)

theorem convex_upperClosure (S : Set Point) : Convex ℝ (upperClosure S) := by
  rintro x ⟨u, hu, hxu⟩ y ⟨v, hv, hyv⟩ a b ha hb hab
  exact ⟨a*u + b*v, add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb), (convex_convexHull ℝ S) hxu hyv ha hb hab⟩

theorem upperClosure_mono {S T : Set Point} (h : S ⊆ T) :
    upperClosure S ⊆ upperClosure T := by
  rintro p ⟨z, hz, hp⟩
  exact ⟨z, hz, convexHull_mono h hp⟩

@[simp] theorem upperClosure_empty : upperClosure ∅ = ∅ := by
  ext p
  simp [upperClosure]

@[simp] theorem upperClosure_singleton (p : Point) :
    upperClosure {p} = {q | q.1 = p.1 ∧ q.2 ≤ p.2} := by
  ext q
  simp [upperClosure, Prod.ext_iff, and_comm]

/-- An extreme point cannot lie strictly below another point of the closure. -/
theorem upperVertex_top {S : Set Point} {p : Point} (hp : p ∈ upperVertices S)
    {y : ℝ} (hy : (p.1, y) ∈ upperClosure S) : y ≤ p.2 := by
  by_contra! h
  obtain ⟨z, hz, hcz⟩ := hy
  have hlow : (p.1, 2*p.2-y) ∈ upperClosure S := ⟨z, by dsimp at *; linarith, hcz⟩
  have hseg : p ∈ openSegment ℝ (p.1, y) (p.1, 2*p.2-y) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp <;> ring
  have he := hp.2 (show (p.1,y) ∈ upperClosure S from ⟨z, hz, hcz⟩) hlow hseg
  exact h.ne' (congrArg Prod.snd he)

theorem upperVertices_subset (S : Set Point) : upperVertices S ⊆ S := by
  intro p hp
  obtain ⟨z, hz, hpz⟩ := hp.1
  have he := le_antisymm (upperVertex_top hp (convexHull_subset_upperClosure S hpz)) hz
  subst z
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset (convexHull_subset_upperClosure S)
      ⟨hpz, hp⟩)

/-- The ordinate of the dual line at abscissa `t`. -/
noncomputable def dual (p : Point) (t : ℝ) : ℝ := p.1 * t - p.2

/-- The pointwise minimum ordinate. The nonempty witness excludes the empty envelope. -/
noncomputable def envelope (S : Finset Point) (hS : S.Nonempty) (t : ℝ) : ℝ :=
  S.inf' hS (fun p => dual p t)

theorem envelope_le {S : Finset Point} {p : Point} (hp : p ∈ S) (t : ℝ) :
    envelope S ⟨p, hp⟩ t ≤ dual p t := Finset.inf'_le _ hp

theorem le_envelope_iff {S : Finset Point} {hS : S.Nonempty} {c t : ℝ} :
    c ≤ envelope S hS t ↔ ∀ p ∈ S, c ≤ dual p t := Finset.le_inf'_iff _ _

theorem envelope_attained (S : Finset Point) (hS : S.Nonempty) (t : ℝ) :
    ∃ p ∈ S, dual p t = envelope S hS t := by
  obtain ⟨p, hp, h⟩ := S.exists_min_image (fun p => dual p t) hS
  exact ⟨p, hp, le_antisymm (le_envelope_iff.mpr h) (envelope_le hp t)⟩

/-- Vertical queries on the lower envelope answer primal upper extreme queries. -/
theorem extreme_dual {S : Finset Point} {p : Point} (hp : p ∈ S) (t : ℝ) :
    dual p t = envelope S ⟨p, hp⟩ t ↔
      ∀ q ∈ S, (-t)*q.1 + q.2 ≤ (-t)*p.1 + p.2 := by
  constructor
  · intro h q hq
    have hle := h.le.trans (envelope_le hq t)
    unfold dual at hle
    linarith
  · intro h
    refine le_antisymm (le_envelope_iff.mpr ?_) (envelope_le hp t)
    intro q hq
    specialize h q hq
    unfold dual
    linarith

/-- Finite-slope contact through a query, including contact along a whole face. -/
theorem tangent_dual {S : Finset Point} (hS : S.Nonempty) (q : Point) (t : ℝ) :
    dual q t = envelope S hS t ↔
      (∀ p ∈ S, p.2 ≤ q.2 + t*(p.1-q.1)) ∧
      ∃ p ∈ S, p.2 = q.2 + t*(p.1-q.1) := by
  constructor
  · intro he
    obtain ⟨p, hp, hp'⟩ := envelope_attained S hS t
    refine ⟨fun v hv => ?_, p, hp, ?_⟩
    · have := he.le.trans (envelope_le hv t)
      unfold dual at this
      linarith
    · have := he.trans hp'.symm
      unfold dual at this
      linarith
  · rintro ⟨hl, p, hp, he⟩
    apply le_antisymm
    · apply le_envelope_iff.mpr
      intro v hv
      specialize hl v hv
      unfold dual
      linarith
    · apply (envelope_le hp t).trans
      unfold dual
      linarith

/-- Increasing dual time traverses the primal vertices from right to left. -/
theorem active_antitone {S : Finset Point} {a b : Point} (ha : a ∈ S) (hb : b ∈ S)
    {s t : ℝ} (hst : s < t)
    (h₁ : dual a s = envelope S ⟨a, ha⟩ s)
    (h₂ : dual b t = envelope S ⟨b, hb⟩ t) : b.1 ≤ a.1 := by
  have hab := h₁.le.trans (envelope_le hb s)
  have hba := h₂.le.trans (envelope_le ha t)
  unfold dual at hab hba
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hst)]

end DCH
