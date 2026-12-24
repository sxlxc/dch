module

public import DCH.Geometry
import Mathlib.Tactic

/-! # Exposed and extreme vertices of the finite upper hull

For an extreme point, every chord straddling its abscissa passes strictly
below it. The slopes to the left and to the right therefore admit two
separating slopes, also when one of these finite families is empty.
-/

@[expose] public section

namespace DCH

open Set

noncomputable def edgeSlope (p q : Point) : ℝ := (q.2 - p.2) / (q.1 - p.1)

private theorem slopes_of_chord {S : Set Point} {p l r : Point}
    (hl : l ∈ S) (hr : r ∈ S) (hlp : l.1 < p.1) (hpr : p.1 < r.1)
    (hbelow : ∀ z, (p.1, z) ∈ openSegment ℝ l r → (p.1, z) ∈ upperClosure S → z < p.2) :
    edgeSlope p r < edgeSlope l p := by
  let a := (r.1 - p.1) / (r.1 - l.1)
  let b := (p.1 - l.1) / (r.1 - l.1)
  have ha : 0 < a := div_pos (sub_pos.mpr hpr) (sub_pos.mpr (hlp.trans hpr))
  have hb : 0 < b := div_pos (sub_pos.mpr hlp) (sub_pos.mpr (hlp.trans hpr))
  have hn : r.1 - l.1 ≠ 0 := (sub_pos.mpr (hlp.trans hpr)).ne'
  have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
  have hx : a*l.1 + b*r.1 = p.1 := by dsimp [a,b]; field_simp; ring
  have hchord : (p.1, a*l.2 + b*r.2) ∈ upperClosure S := by
    have hc := convex_upperClosure S (subset_upperClosure S hl)
      (subset_upperClosure S hr) ha.le hb.le hab
    convert hc using 1
    exact Prod.ext hx.symm rfl
  have hy := hbelow (a*l.2+b*r.2) ⟨a,b,ha,hb,hab,Prod.ext hx rfl⟩ hchord
  dsimp [a,b] at hy
  unfold edgeSlope
  apply (div_lt_div_iff₀ (sub_pos.mpr hpr) (sub_pos.mpr hlp)).mpr
  field_simp [sub_pos.mpr (hlp.trans hpr)] at hy
  linarith

/-- A strict upper vertex has strictly decreasing slopes to any inputs
on its opposite sides. -/
theorem upperVertex_slopes {S : Set Point} {p l r : Point} (hp : p ∈ upperVertices S)
    (hl : l ∈ S) (hr : r ∈ S) (hlp : l.1 < p.1) (hpr : p.1 < r.1) :
    edgeSlope p r < edgeSlope l p := by
  apply slopes_of_chord hl hr hlp hpr
  intro z hseg hcl
  refine lt_of_le_of_ne (upperVertex_top hp hcl) ?_
  rintro rfl
  exact hlp.ne (congrArg Prod.fst (hp.2 (subset_upperClosure S hl) (subset_upperClosure S hr) hseg))

theorem slopes_of_above {S : Set Point} {p l r : Point} (hp : p ∉ upperClosure S)
    (hl : l ∈ S) (hr : r ∈ S) (hlp : l.1 < p.1) (hpr : p.1 < r.1) :
    edgeSlope p r < edgeSlope l p := by
  apply slopes_of_chord hl hr hlp hpr
  rintro z _ ⟨w, hw, hxw⟩
  exact lt_of_not_ge fun h => hp ⟨w, h.trans hw, hxw⟩

/-- All inputs of the same abscissa other than this upper vertex are lower. -/
theorem upperVertex_column {S : Set Point} {p q : Point} (hp : p ∈ upperVertices S)
    (hq : q ∈ S) (he : q.1 = p.1) (hn : q ≠ p) : q.2 < p.2 := by
  have hm : (p.1, q.2) ∈ upperClosure S := by rw [← he]; exact subset_upperClosure S hq
  exact lt_of_le_of_ne (upperVertex_top hp hm) fun h₂ => hn (Prod.ext he h₂)

private theorem exists_support_interval {S : Finset Point} {p : Point}
    (hcolumn : ∀ q ∈ S, q.1 = p.1 → q ≠ p → q.2 < p.2)
    (hslopes : ∀ l ∈ S, ∀ r ∈ S, l.1 < p.1 → p.1 < r.1 → edgeSlope p r < edgeSlope l p) :
    ∃ s t : ℝ, s < t ∧ ∀ u ∈ Ioo s t, ∀ q ∈ S, q ≠ p → dual p u < dual q u := by
  classical
  let lo := (S.filter fun q => p.1 < q.1).image (edgeSlope p)
  let hi := (S.filter fun q => q.1 < p.1).image (fun q => edgeSlope q p)
  have hcut : ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hrS, hpr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hlS, hlp⟩ := Finset.mem_filter.mp hl
    exact hslopes _ hlS _ hrS hlp hpr
  obtain ⟨s, hs₁, hs₂⟩ := lo.exists_between' hi hcut
  obtain ⟨t, ht₁, ht₂⟩ := ({s} : Finset ℝ).exists_between' hi
    (by simpa using hs₂)
  have hst : s < t := ht₁ s (by simp)
  refine ⟨s, t, hst, ?_⟩
  intro u hu q hq hn
  rcases lt_trichotomy q.1 p.1 with hl | he | hr
  · have hslope := hu.2.trans (ht₂ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hl⟩)))
    have hmul := (lt_div_iff₀ (sub_pos.mpr hl)).mp hslope
    unfold dual
    linarith
  · have hcol := hcolumn _ hq he hn
    unfold dual
    rw [he]
    linarith
  · have hslope := (hs₁ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hr⟩))).trans hu.1
    have hmul := (div_lt_iff₀ (sub_pos.mpr hr)).mp hslope
    unfold dual
    linarith

/-- Two bounding slopes suffice to expose the vertex strictly on the
entire open interval between them. -/
theorem upperVertex_exposed_interval {S : Finset Point} {p : Point}
    (hp : p ∈ upperVertices S) :
    ∃ s t : ℝ, s < t ∧ ∀ u ∈ Ioo s t, ∀ q ∈ S, q ≠ p → dual p u < dual q u := by
  exact exists_support_interval (fun _ hq => upperVertex_column hp hq)
    (fun _ hl _ hr => upperVertex_slopes hp hl hr)

theorem support_interval_of_above {S : Finset Point} {p : Point}
    (hp : p ∉ upperClosure S) :
    ∃ s t : ℝ, s < t ∧ ∀ u ∈ Ioo s t, ∀ q ∈ S, dual p u < dual q u := by
  have hnot : p ∉ S := fun h => hp (subset_upperClosure _ h)
  obtain ⟨s,t,hst,h⟩ := exists_support_interval (S := S) (p := p) (by
    intro q hq he _
    apply lt_of_not_ge
    intro hle
    apply hp
    refine ⟨q.2, hle, ?_⟩
    rw [← he]
    exact subset_convexHull ℝ _ hq)
    (fun _ hl _ hr => slopes_of_above hp hl hr)
  exact ⟨s,t,hst,fun u hu q hq => h u hu q hq (fun e => hnot (e ▸ hq))⟩

/-- Supporting inequalities on the inputs extend to the full upper closure. -/
theorem dual_le_on_upperClosure {S : Set Point} {c t : ℝ}
    (hs : ∀ p ∈ S, c ≤ dual p t) : ∀ p ∈ upperClosure S, c ≤ dual p t := by
  have hconv : Convex ℝ {p : Point | c ≤ dual p t} := by
    intro x hx y hy a b ha hb hab
    change c ≤ (a*x.1+b*y.1)*t - (a*x.2+b*y.2)
    change c ≤ x.1*t-x.2 at hx
    change c ≤ y.1*t-y.2 at hy
    calc
      c = a*c + b*c := by rw [← add_mul, hab, one_mul]
      _ ≤ a*(x.1*t-x.2) + b*(y.1*t-y.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by ring
  rintro p ⟨z, hz, hpz⟩
  have h := convexHull_min (show S ⊆ {p : Point | c ≤ dual p t} from fun p hp => hs p hp) hconv hpz
  change c ≤ p.1*t-z at h
  unfold dual
  linarith

private theorem left_dual_eq_of_segment {x y p : Point} {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (he : a • x + b • y = p)
    (hx : dual p t ≤ dual x t) (hy : dual p t ≤ dual y t) : dual x t = dual p t := by
  have hsum : a*dual x t + b*dual y t = dual p t := by
    rw [← he]
    unfold dual
    change _ = (a*x.1+b*y.1)*t - (a*x.2+b*y.2)
    ring
  refine le_antisymm ?_ hx
  by_contra! h
  have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha) (mul_le_mul_of_nonneg_left hy hb.le)
  rw [← add_mul, hab, one_mul, hsum] at this
  exact (lt_irrefl _ this)

/-- Two distinct support slopes at a point of the closure force extremality. -/
theorem upperVertex_of_two_supports {S : Set Point} {p : Point} (hp : p ∈ upperClosure S)
    {s t : ℝ} (hst : s ≠ t) (hs : ∀ q ∈ S, dual p s ≤ dual q s)
    (ht : ∀ q ∈ S, dual p t ≤ dual q t) : p ∈ upperVertices S := by
  refine ⟨hp, ?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,he⟩
  have h₁ := left_dual_eq_of_segment ha hb hab he (dual_le_on_upperClosure hs x hx)
    (dual_le_on_upperClosure hs y hy)
  have h₂ := left_dual_eq_of_segment ha hb hab he (dual_le_on_upperClosure ht x hx)
    (dual_le_on_upperClosure ht y hy)
  unfold dual at h₁ h₂
  have hzero : (x.1-p.1)*(s-t)=0 := by linarith
  have hfst := sub_eq_zero.mp (eq_zero_or_eq_zero_of_mul_eq_zero hzero |>.resolve_right (sub_ne_zero.mpr hst))
  exact Prod.ext hfst (by rw [hfst] at h₁; linarith)

/-- Paper Lemma 3. An input is a vertex of the upper closure exactly when
its dual line agrees with the lower envelope on an interval of positive length. -/
theorem upperVertices_dual {S : Finset Point} {p : Point} (hp : p ∈ S) :
    p ∈ upperVertices S ↔ ∃ s t : ℝ, s < t ∧ ∀ u ∈ Ioo s t,
      dual p u = envelope S ⟨p, hp⟩ u := by
  constructor
  · intro hv
    obtain ⟨s,t,hst,h⟩ := upperVertex_exposed_interval hv
    refine ⟨s,t,hst, fun u hu => le_antisymm (le_envelope_iff.mpr ?_) (envelope_le hp u)⟩
    intro q hq
    rcases eq_or_ne q p with rfl | hn
    · rfl
    · exact (h u hu q hq hn).le
  · rintro ⟨s,t,hst,h⟩
    obtain ⟨v,hsv,hvt⟩ := exists_between hst
    obtain ⟨u,hsu,huv⟩ := exists_between hsv
    exact upperVertex_of_two_supports (subset_upperClosure _ hp) huv.ne
      (fun q hq => (h u ⟨hsu, huv.trans hvt⟩).le.trans (envelope_le hq u))
      (fun q hq => (h v ⟨hsv, hvt⟩).le.trans (envelope_le hq v))

/-- Finite, coordinate-only test for a strict upper vertex. -/
theorem upperVertex_iff_slopes {S : Finset Point} {p : Point} :
    p ∈ upperVertices S ↔ p ∈ S ∧
      (∀ q ∈ S, q.1 = p.1 → q ≠ p → q.2 < p.2) ∧
      (∀ l ∈ S, ∀ r ∈ S, l.1 < p.1 → p.1 < r.1 → edgeSlope p r < edgeSlope l p) := by
  constructor
  · intro hp
    exact ⟨upperVertices_subset _ hp, fun _ hq => upperVertex_column hp hq,
      fun _ hl _ hr => upperVertex_slopes hp hl hr⟩
  · rintro ⟨hp,hcol,hslopes⟩
    obtain ⟨s,t,hst,h⟩ := exists_support_interval hcol hslopes
    apply (upperVertices_dual hp).mpr
    refine ⟨s,t,hst,fun u hu => le_antisymm (le_envelope_iff.mpr ?_) (envelope_le hp u)⟩
    intro q hq
    rcases eq_or_ne q p with rfl | hn
    · rfl
    · exact (h u hu q hq hn).le

end DCH
