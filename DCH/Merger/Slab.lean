module

public import DCH.Merger.Maximal
import Mathlib.Tactic

/-! Chord clearance on a certificate slab (§4.6 and Lemma 12). An effective
shortcut restricts only the slab where the clipping line is active. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

theorem chord_graph {a b : Point} (hx : a.1 < b.1) {x : ℝ}
    (h : x ∈ Icc a.1 b.1) : (x,edgeHeight a b x) ∈ segment ℝ a b := by
  let A := (b.1-x)/(b.1-a.1)
  let B := (x-a.1)/(b.1-a.1)
  have den := sub_pos.mpr hx
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr h.2) den.le
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr h.1) den.le
  have hab : A+B=1 := by dsimp [A,B]; field_simp; ring
  have h₁ : A*a.1+B*b.1 = x := by dsimp [A,B]; field_simp; ring
  have h₂ : A*a.2+B*b.2 = edgeHeight a b x := by
    dsimp [A,B,edgeHeight,edgeSlope]; field_simp; ring
  exact ⟨A,B,hA,hB,hab,Prod.ext h₁ h₂⟩

theorem edgeHeight_ge_in_slab {a b : Point} (h : a.1 < b.1) {m k : ℝ}
    (ha : m*a.1+k ≤ a.2) (hb : m*b.1+k ≤ b.2) {x : ℝ} (hx : x ∈ Icc a.1 b.1) :
    m*x+k ≤ edgeHeight a b x := by
  obtain ⟨u,v,hu,hv,huv,he⟩ := chord_graph h hx
  have h₁ : u*a.1+v*b.1=x := congrArg Prod.fst he
  have h₂ : u*a.2+v*b.2=edgeHeight a b x := congrArg Prod.snd he
  have := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
  linear_combination (norm := first | ring_nf; norm_num) this - k * huv - m * h₁ + h₂

private theorem upperClosure_down {S : Finset Point} {p : Point} (hp : p ∈ upperClosure S)
    {z : ℝ} (hz : z ≤ p.2) : (p.1,z) ∈ upperClosure S := by
  obtain ⟨w,hw,hm⟩ := hp
  exact ⟨w,hz.trans hw,hm⟩

/-- The chord between the two positive-width exits lies strictly above every
point of the original inner upper closure throughout the certificate slab. -/
theorem pointChord_clear {S T : Finset Point} {H : Finset Shortcut} (c : PointCertificate S T H)
    (hx : c.left.1 < c.right.1) {p : Point} (hp : p ∈ upperClosure S) (hsl : p.1 ∈ c.interval) :
    p.2 < edgeHeight c.left c.right p.1 := by
  by_contra! hle
  have hh := upperClosure_down hp hle
  have hs := chord_graph hx hsl
  have hmem := (line[ℝ,c.left,c.right]).convex.segment_subset (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hs
  exact Set.disjoint_left.mp (lineMeetingRaysAvoidsClosure c.rays c.leftPos c.rightPos hx) hmem hh

/-- At any strictly interior abscissa, frontier membership of a graph point
of the opposite upper region forces it to lie on or above the exit chord. -/
theorem pointChord_below_outer {S T : Finset Point} {H : Finset Shortcut}
    (c : PointCertificate S T H) (hx : c.left.1 < c.right.1) {x : Point}
    (hm : x ∈ frontier (clippedRegion (upperClosure T) H)) (hsl : x.1 ∈ Ioo c.left.1 c.right.1) :
    edgeHeight c.left c.right x.1 ≤ x.2 := by
  let B := clippedRegion (upperClosure T) H
  have hclosed : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have hl : c.left ∈ B := hclosed.closure_eq ▸ c.leftExit.1
  have hr : c.right ∈ B := hclosed.closure_eq ▸ c.rightExit.1
  have hconv := convex_clippedRegion (convex_upperClosure T) H
  have chord := hconv.segment_subset hl hr (chord_graph hx ⟨hsl.1.le,hsl.2.le⟩)
  apply frontier_top_at_interior_abscissa hm _ chord
  rcases lt_trichotomy x.1 c.origin.1 with h | h | h
  · let a := (c.origin.1-x.1)/(c.origin.1-c.left.1)
    have den := sub_pos.mpr (hsl.1.trans h)
    have hA : 0 < a := div_pos (sub_pos.mpr h) den
    have hA' : a < 1 := by dsimp [a]; apply (div_lt_one den).mpr; linarith [hsl.1]
    refine ⟨AffineMap.lineMap c.origin c.left a,
      hconv.openSegment_interior_self_subset_interior c.inside hl
        (lineMap_mem_openSegment ℝ _ _ ⟨hA,hA'⟩), ?_⟩
    simp [AffineMap.lineMap_apply_module,a]
    field_simp
    ring
  · exact ⟨c.origin,c.inside,h.symm⟩
  · let a := (x.1-c.origin.1)/(c.right.1-c.origin.1)
    have den := sub_pos.mpr (h.trans hsl.2)
    have hA : 0 < a := div_pos (sub_pos.mpr h) den
    have hA' : a < 1 := by dsimp [a]; apply (div_lt_one den).mpr; linarith [hsl.2]
    refine ⟨AffineMap.lineMap c.origin c.right a,
      hconv.openSegment_interior_self_subset_interior c.inside hr
        (lineMap_mem_openSegment ℝ _ _ ⟨hA,hA'⟩), ?_⟩
    simp [AffineMap.lineMap_apply_module,a]
    field_simp
    ring

/-- A proposed cut inside a positive-width point certificate clears the
original inner upper closure between its two actual cutting points. -/
theorem cut_in_point_certificate {S T : Finset Point} {H : Finset Shortcut}
    (c : PointCertificate S T H) (h : Shortcut)
    (a : h.left ∈ frontier (clippedRegion (upperClosure T) H))
    (b : h.right ∈ frontier (clippedRegion (upperClosure T) H))
    (hl : c.left.1 < h.left.1) (hr : h.right.1 < c.right.1)
    {p : Point} (hp : p ∈ upperClosure S) (hx : p.1 ∈ Icc h.left.1 h.right.1) :
    p.2 < h.height p.1 := by
  have w := (hl.trans h.ordered).trans hr
  have left := pointChord_below_outer c w a ⟨hl,h.ordered.trans hr⟩
  have right := pointChord_below_outer c w b ⟨hl.trans h.ordered,hr⟩
  have houter := pointChord_clear c w hp ⟨hl.le.trans hx.1,hx.2.trans hr.le⟩
  apply houter.trans_le
  let m := edgeSlope c.left c.right
  let k := c.left.2-m*c.left.1
  have repr (x : ℝ) : edgeHeight c.left c.right x = m*x+k := by dsimp [m,k,edgeHeight]; ring
  rw [repr] at left right ⊢
  exact edgeHeight_ge_in_slab h.ordered left right hx

end DCH
