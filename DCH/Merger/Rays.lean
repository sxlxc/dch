module

public import DCH.Merger.Shortcut
public import DCH.Geometry.Tangents
import Mathlib.Tactic

/-! Actual supporting edges and their prolongations at upper vertices (§4.4).
A missing neighbor contributes a vertical ray. -/

@[expose] public section
noncomputable section

namespace DCH
open Set

/-- The finite slopes are attained by a distinct point on the appropriate
supporting edge. At a vertical side the corresponding field is absent. -/
structure VertexRays (S : Finset Point) (p : Point) where
  vertex : p ∈ upperVertices S
  toRight : Option ℝ
  toLeft : Option ℝ
  rightEdge : match toRight with
    | none => ∀ q ∈ S, q.1 ≤ p.1
    | some t => (∃ q ∈ S, p.1 < q.1 ∧ edgeSlope p q = t) ∧ t ∈ Envelope.activity S p
  leftEdge : match toLeft with
    | none => ∀ q ∈ S, p.1 ≤ q.1
    | some t => (∃ q ∈ S, q.1 < p.1 ∧ edgeSlope q p = t) ∧ t ∈ Envelope.activity S p

namespace VertexRays

private theorem same_column {S : Finset Point} {p q : Point} (hp : p ∈ upperVertices S)
    (hq : q ∈ S) (hx : q.1 = p.1) (t : ℝ) : dual p t ≤ dual q t := by
  rcases eq_or_ne q p with rfl | hn
  · rfl
  have := upperVertex_column hp hq hx hn
  unfold dual
  rw [hx]
  linarith

/-- Every strict upper vertex has both incident supports, including side
supports at the ends and the two coincident rays of a one-column input. -/
theorem exists_at {S : Finset Point} {p : Point} (hp : p ∈ upperVertices S) :
    Nonempty (VertexRays S p) := by
  classical
  let R := S.filter (fun q => p.1 < q.1)
  let L := S.filter (fun q => q.1 < p.1)
  let tR := if h : R.Nonempty then some (R.sup' h (edgeSlope p)) else none
  let tL := if h : L.Nonempty then some (L.inf' h (fun q => edgeSlope q p)) else none
  refine ⟨⟨hp, tR, tL, ?_, ?_⟩⟩
  · by_cases hr : R.Nonempty <;> simp only [tR, hr, dite_true, dite_false]
    ·
      obtain ⟨r, hrR, he⟩ := Finset.exists_mem_eq_sup' hr (edgeSlope p)
      obtain ⟨hrS, hx⟩ := Finset.mem_filter.mp hrR
      refine ⟨⟨r, hrS, hx, he.symm⟩, ?_⟩
      intro q hq
      rcases lt_trichotomy q.1 p.1 with hl | hc | hr'
      · rw [he]; exact (dual_le_left hl _).mpr ((upperVertex_slopes hp hq hrS hl hx).le)
      · exact same_column hp hq hc _
      · exact (dual_le_right hr' _).mpr (Finset.le_sup' _ (Finset.mem_filter.mpr ⟨hq, hr'⟩))
    · exact fun q hq => le_of_not_gt (fun hx => hr ⟨q, Finset.mem_filter.mpr ⟨hq,hx⟩⟩)
  · by_cases hl : L.Nonempty <;> simp only [tL, hl, dite_true, dite_false]
    ·
      obtain ⟨l, hlL, he⟩ := Finset.exists_mem_eq_inf' hl (fun q => edgeSlope q p)
      obtain ⟨hlS, hx⟩ := Finset.mem_filter.mp hlL
      refine ⟨⟨l, hlS, hx, he.symm⟩, ?_⟩
      intro q hq
      rcases lt_trichotomy q.1 p.1 with hl' | hc | hr
      · exact (dual_le_left hl' _).mpr (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, hl'⟩))
      · exact same_column hp hq hc _
      · rw [he]; exact (dual_le_right hr _).mpr ((upperVertex_slopes hp hlS hq hx hr).le)
    · exact fun q hq => le_of_not_gt (fun hx => hl ⟨q, Finset.mem_filter.mpr ⟨hq,hx⟩⟩)

def leftPoint {S p} (r : VertexRays S p) (a : ℝ) : Point :=
  match r.toRight with
  | none => (p.1, p.2+a)
  | some t => (p.1-a, p.2-a*t)

def rightPoint {S p} (r : VertexRays S p) (b : ℝ) : Point :=
  match r.toLeft with
  | none => (p.1, p.2+b)
  | some t => (p.1+b, p.2+b*t)

theorem closure_x_le {S : Finset Point} {t : ℝ} (hs : ∀ p ∈ S, p.1 ≤ t)
    {q : Point} (hq : q ∈ upperClosure S) : q.1 ≤ t := by
  obtain ⟨z, _, hcz⟩ := hq
  exact (show (q.1,z) ∈ {p : Point | p.1 ≤ t} from convexHull_min hs
    (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear t) hcz)

theorem closure_x_ge {S : Finset Point} {t : ℝ} (hs : ∀ p ∈ S, t ≤ p.1)
    {q : Point} (hq : q ∈ upperClosure S) : t ≤ q.1 := by
  obtain ⟨z, _, hcz⟩ := hq
  exact (show (q.1,z) ∈ {p : Point | t ≤ p.1} from convexHull_min hs
    (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear t) hcz)

private theorem interior_column_empty {S : Finset Point} {t : ℝ} (hs : ∀ p ∈ S, p.1 = t) :
    interior (upperClosure S) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hx := closure_x_ge (fun p hp => (hs p hp).ge) (interior_subset hq)
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have near : (q.1+ε/2, q.2) ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp [abs_of_pos he, he]
  have hle := closure_x_le (fun p hp => (hs p hp).le) (hb near)
  change q.1+ε/2 ≤ t at hle
  linarith

end VertexRays

/-- At positive width the complete chord line even misses the closed upper
region. Strict support-slope separation at the origin supplies the gap. -/
theorem lineMeetingRaysAvoidsClosure {S : Finset Point} {p : Point} (r : VertexRays S p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxw : (r.leftPoint a).1 < (r.rightPoint b).1) :
    Disjoint (line[ℝ, r.leftPoint a, r.rightPoint b] : Set Point) (upperClosure S) := by
  have leftEdge := r.leftEdge
  have rightEdge := r.rightEdge
  apply Set.disjoint_left.mpr
  intro q hq hcl
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  let x := r.leftPoint a
  let y := r.rightPoint b
  have ex : (AffineMap.lineMap x y t).1 = (1-t)*x.1+t*y.1 := by
    simp [AffineMap.lineMap_apply_module]
  have ey : (AffineMap.lineMap x y t).2 = (1-t)*x.2+t*y.2 := by
    simp [AffineMap.lineMap_apply_module]
  cases hR : r.toRight with
  | none =>
    rw [hR] at rightEdge
    cases hL : r.toLeft with
    | none => simp [VertexRays.leftPoint,VertexRays.rightPoint,hR,hL] at hxw
    | some m =>
      rw [hL] at leftEdge
      have hx := VertexRays.closure_x_le rightEdge hcl
      have hy := dual_le_on_upperClosure leftEdge.2 _ hcl
      change (AffineMap.lineMap x y t).1 ≤ p.1 at hx
      change dual p m ≤ dual (AffineMap.lineMap x y t) m at hy
      rw [ex] at hx
      unfold dual at hy
      rw [ex, ey] at hy
      simp [x, y, VertexRays.leftPoint, VertexRays.rightPoint, hR,hL] at hx hy
      have ht : t ≤ 0 := by by_contra! ht; nlinarith [mul_pos ht hb]
      nlinarith [mul_pos (by linarith : 0 < 1-t) ha]
  | some k =>
    rw [hR] at rightEdge
    cases hL : r.toLeft with
    | none =>
      rw [hL] at leftEdge
      have hx := VertexRays.closure_x_ge leftEdge hcl
      have hy := dual_le_on_upperClosure rightEdge.2 _ hcl
      change p.1 ≤ (AffineMap.lineMap x y t).1 at hx
      change dual p k ≤ dual (AffineMap.lineMap x y t) k at hy
      rw [ex] at hx
      unfold dual at hy
      rw [ex, ey] at hy
      simp [x, y, VertexRays.leftPoint, VertexRays.rightPoint, hR,hL] at hx hy
      by_cases ht : 1 ≤ t
      · nlinarith [mul_pos (by linarith : 0 < t) hb]
      · nlinarith [mul_pos (by linarith : 0 < 1-t) ha]
    | some m =>
      rw [hL] at leftEdge
      obtain ⟨l, hls, hlx, hlk⟩ := leftEdge.1
      obtain ⟨w, hws, hwx, hwm⟩ := rightEdge.1
      have hkm : k < m := hwm ▸ hlk ▸ upperVertex_slopes r.vertex hls hws hlx hwx
      have hk := dual_le_on_upperClosure rightEdge.2 _ hcl
      have hm := dual_le_on_upperClosure leftEdge.2 _ hcl
      change dual p k ≤ dual (AffineMap.lineMap x y t) k at hk
      change dual p m ≤ dual (AffineMap.lineMap x y t) m at hm
      unfold dual at hk hm
      rw [ex,ey] at hk hm
      simp [x,y,VertexRays.leftPoint,VertexRays.rightPoint,hR,hL] at hk hm
      by_cases ht : 0 < t
      · nlinarith [mul_pos (mul_pos ht hb) (sub_pos.mpr hkm)]
      · nlinarith [mul_pos (mul_pos (by linarith : 0 < 1-t) ha) (sub_pos.mpr hkm)]

/-- Paper Lemma 11, with the positive intersection parameters required at the
common apex. An arbitrary line is specified by a pair of distinct points. -/
theorem lineMeetingRaysAvoidsInterior {S : Finset Point} {p : Point} (r : VertexRays S p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u v : Point} (_huv : u ≠ v)
    (hl : r.leftPoint a ∈ line[ℝ, u, v]) (hr : r.rightPoint b ∈ line[ℝ, u, v]) :
    Disjoint (line[ℝ, u, v] : Set Point) (interior (upperClosure S)) := by
  have leftEdge := r.leftEdge
  have rightEdge := r.rightEdge
  by_cases single : r.toRight = none ∧ r.toLeft = none
  · rw [single.1] at rightEdge
    rw [single.2] at leftEdge
    rw [VertexRays.interior_column_empty (fun q hq => (rightEdge q hq).antisymm (leftEdge q hq))]
    exact disjoint_empty _
  have distinct : r.leftPoint a ≠ r.rightPoint b := by
    intro he
    have hx := congrArg Prod.fst he
    cases heR : r.toRight <;> cases heL : r.toLeft <;>
      simp [VertexRays.leftPoint, VertexRays.rightPoint, heR, heL] at hx single <;> linarith
  have he := affineSpan_pair_eq_of_mem_of_mem_of_ne hl hr distinct
  apply Set.disjoint_left.mpr
  intro q hq hint
  have hq' : q ∈ line[ℝ, r.leftPoint a, r.rightPoint b] := he.symm ▸ hq
  have hxw : (r.leftPoint a).1 < (r.rightPoint b).1 := by
    cases hR : r.toRight <;> cases hL : r.toLeft <;>
      simp [VertexRays.leftPoint,VertexRays.rightPoint,hR,hL] at single ⊢ <;> linarith
  exact Set.disjoint_left.mp (lineMeetingRaysAvoidsClosure r ha hb hxw) hq' (interior_subset hint)

end DCH
