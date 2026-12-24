module

public import DCH.Merger.CertificateSlab
public import DCH.Merger.Selection
import Mathlib.Tactic

/-! # Ordinary boundary certificates at a transverse equality

A point-certificate extent cannot pass a finite, nonvertical equality. Its
exit chord is strictly above the inner closure, while the outer frontier on
the same interior column lies on or above that chord. This confines the
overlap witness supplied by maximality to the last selected origin in the
streak.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "B" => clippedRegion (upperClosure T) H
local notation "C" => PointCertificate S T H

/-- A common boundary point cannot occur strictly between the abscissas of
a single point certificate's ray exits. -/
theorem PointCertificate.equality_outside_open (c : C) {e : Point}
    (hi : e ∈ upperClosure S) (ho : e ∈ frontier B) : e.1 ∉ Ioo c.left.1 c.right.1 := by
  intro hx
  have above := pointChord_clear c (hx.1.trans hx.2) hi ⟨hx.1.le,hx.2.le⟩
  exact above.not_ge (pointChord_below_outer c (hx.1.trans hx.2) ho hx)

private theorem left_congr {c d : C} (h : c.origin = d.origin) : c.left.1 = d.left.1 := by
  have heq := PointCertificate.interval_congr h
  have hc : c.left.1 ∈ c.interval := ⟨le_rfl,c.origin_mem.1.trans c.origin_mem.2⟩
  have hd : d.left.1 ∈ d.interval := ⟨le_rfl,d.origin_mem.1.trans d.origin_mem.2⟩
  exact le_antisymm ((heq.symm ▸ hd : d.left.1 ∈ c.interval).1) ((heq ▸ hc : c.left.1 ∈ d.interval).1)

private theorem right_congr {c d : C} (h : c.origin = d.origin) : c.right.1 = d.right.1 := by
  have heq := PointCertificate.interval_congr h
  have hc : c.right.1 ∈ c.interval := ⟨c.origin_mem.1.trans c.origin_mem.2,le_rfl⟩
  have hd : d.right.1 ∈ d.interval := ⟨d.origin_mem.1.trans d.origin_mem.2,le_rfl⟩
  exact le_antisymm ((heq ▸ hc : c.right.1 ∈ d.interval).2) ((heq.symm ▸ hd : d.right.1 ∈ c.interval).2)

private theorem right_mono {c d : C} (h : c.origin.1 ≤ d.origin.1) : c.right.1 ≤ d.right.1 := by
  rcases h.eq_or_lt with he | h
  · exact (right_congr (upperVertex_x_injective c.rays.vertex d.rays.vertex he)).le
  · exact c.right_exit_mono d h

private theorem left_mono {c d : C} (h : c.origin.1 ≤ d.origin.1) : c.left.1 ≤ d.left.1 := by
  rcases h.eq_or_lt with he | h
  · exact (left_congr (upperVertex_x_injective c.rays.vertex d.rays.vertex he)).le
  · exact c.left_exit_mono d h

/-- If the origin is strictly on the left of the equality, its right exit
cannot go past the equality. The reflected conclusion holds on the right. -/
theorem PointCertificate.exits_at_equality (c : C) {e : Point}
    (hi : e ∈ upperClosure S) (ho : e ∈ frontier B) :
    (c.origin.1 < e.1 → c.right.1 ≤ e.1) ∧ (e.1 < c.origin.1 → e.1 ≤ c.left.1) := by
  have clear := c.equality_outside_open hi ho
  exact ⟨fun he => le_of_not_gt (fun hx => clear ⟨c.origin_mem.1.trans_lt he,hx⟩),
    fun he => le_of_not_gt (fun hx => clear ⟨hx,he.trans_le c.origin_mem.2⟩)⟩

private theorem chord_mem {l r e : Point} (edge : Adjacent (upperVertices S) l r)
    (he : e ∈ segment ℝ l r) : e ∈ upperClosure S :=
  (convex_upperClosure S).segment_subset edge.1.1 edge.2.1.1 he

private theorem edge_on_line {l r e : Point} (hx : l.1 < r.1) (he : e ∈ segment ℝ l r) :
    e.2 = edgeHeight l r e.1 := by
  obtain ⟨u,v,_,_,huv,rfl⟩ := he
  change u*l.2+v*r.2 = edgeHeight l r (u*l.1+v*r.1)
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr hx).ne']
  linear_combination l.1 * r.2 * -huv + l.2 * r.1 * huv

/-- On an ordinary roof crossing a strictly positive turn forces the ray
from the adjacent inner vertex to exit before it reaches the equality. -/
theorem PointCertificate.right_before_crossing (c : C) {r e : Point}
    (edge : Adjacent (upperVertices S) c.origin r) (onEdge : e ∈ segment ℝ c.origin r)
    (outer : e ∈ frontier B) (width : c.origin.1 < e.1)
    (column : ∃ q ∈ interior B, q.1 = e.1) : c.right.1 < e.1 := by
  apply lt_of_le_of_ne ((c.exits_at_equality (chord_mem edge onEdge) outer).1 width)
  intro eq
  have hL := c.rays.leftEdge
  cases sl : c.rays.toLeft with
  | none =>
    exact width.ne (by simpa [PointCertificate.right,VertexRays.rightPoint,sl] using eq)
  | some m =>
    rw [sl] at hL
    obtain ⟨⟨a,ha,hac,ham⟩,_⟩ := hL
    have slopes := upperVertex_slopes c.rays.vertex ha (upperVertices_subset _ edge.2.1) hac edge.2.2.1
    rw [ham] at slopes
    have closed : IsClosed B := (isClosed_upperClosure T).inter
      (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
    have hr : (e.1,c.right.2) ∈ B := by rw [←eq]; exact closed.closure_eq ▸ c.rightExit.1
    have htop := frontier_top_at_interior_abscissa outer column hr
    have yh := edge_on_line edge.2.2.1 onEdge
    have xh : c.origin.1+c.rightTime = e.1 := by simpa [PointCertificate.right,VertexRays.rightPoint,sl] using eq
    simp only [PointCertificate.right,VertexRays.rightPoint,sl] at htop
    rw [yh] at htop
    unfold edgeHeight at htop
    rw [←xh,add_sub_cancel_left] at htop
    linarith [mul_lt_mul_of_pos_left slopes c.rightPos]

/-- Reflection at a strictly interior column of the outer region. -/
theorem PointCertificate.left_after_crossing (c : C) {l e : Point}
    (edge : Adjacent (upperVertices S) l c.origin) (onEdge : e ∈ segment ℝ l c.origin)
    (outer : e ∈ frontier B) (width : e.1 < c.origin.1)
    (column : ∃ q ∈ interior B, q.1 = e.1) : e.1 < c.left.1 := by
  apply lt_of_le_of_ne ((c.exits_at_equality (chord_mem edge onEdge) outer).2 width)
  intro eq
  have hR := c.rays.rightEdge
  cases sl : c.rays.toRight with
  | none =>
    exact width.ne (by simpa [PointCertificate.left,VertexRays.leftPoint,sl] using eq)
  | some m =>
    rw [sl] at hR
    obtain ⟨⟨a,ha,hca,ham⟩,_⟩ := hR
    have slopes := upperVertex_slopes c.rays.vertex (upperVertices_subset _ edge.1) ha edge.2.2.1 hca
    rw [ham] at slopes
    have closed : IsClosed B := (isClosed_upperClosure T).inter
      (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
    have hl : (e.1,c.left.2) ∈ B := by rw [eq]; exact closed.closure_eq ▸ c.leftExit.1
    have htop := frontier_top_at_interior_abscissa outer column hl
    have yh := edge_on_line edge.2.2.1 onEdge
    have anchor : edgeHeight l c.origin e.1 =
        c.origin.2+edgeSlope l c.origin*(e.1-c.origin.1) := by
      unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr edge.2.2.1).ne']
      ring
    have xh : e.1 = c.origin.1-c.leftTime := by simpa [PointCertificate.left,VertexRays.leftPoint,sl] using eq
    simp only [PointCertificate.left,VertexRays.leftPoint,sl] at htop
    rw [yh,anchor,xh] at htop
    have eqdif : c.origin.1-c.leftTime-c.origin.1 = -c.leftTime := by ring
    rw [eqdif,mul_neg] at htop
    linarith [mul_lt_mul_of_pos_left slopes c.leftPos]

/-- The right boundary witness, including an equality on an outer vertical end ray. -/
theorem maximalFamily_boundaryRight {Q : Finset C} (maximal : PointCertificate.Maximal Q)
    (p : C) {l r e : Point} (edge : Adjacent (upperVertices S) l r)
    (onEdge : e ∈ segment ℝ l r) (outer : e ∈ frontier B)
    (inside : l ∈ interior B) (range : p.origin.1 ≤ l.1)
    (noSelected : ∀ d ∈ Q, d.origin.1 ≤ p.origin.1 ∨ e.1 < d.origin.1)
    (width : l.1 < e.1) :
    Nonempty (SlabWitness S T H p.right e) := by
  obtain ⟨c,he⟩ := PointCertificate.exists_at edge.1 inside
  subst l
  obtain ⟨d,hd,t,ht,ht'⟩ := maximal.2 c
  have overlap : c.left.1 ≤ p.right.1 := by
    rcases noSelected d hd with earlier | later
    · exact ht.1.trans (ht'.2.trans (right_mono earlier))
    · have column := interior_abscissa (convex_clippedRegion (convex_upperClosure T) H)
        c.inside d.inside ⟨width.le,later.le⟩
      have htight := c.right_before_crossing edge onEdge outer width column
      have lim := (d.exits_at_equality (chord_mem edge onEdge) outer).2 later
      exact (htight.not_ge (lim.trans (ht'.1.trans ht.2))).elim
  have clear := right_exit_above_outgoing p c edge range ((rightTest_iff p c).mpr overlap)
  exact ⟨.boundaryRight ⟨p.right,e,c.origin,r,edge,onEdge,outer,p.rightExit,clear⟩⟩

/-- Reflected generic left boundary case. -/
theorem maximalFamily_boundaryLeft {Q : Finset C} (maximal : PointCertificate.Maximal Q)
    (p : C) {l r e : Point} (edge : Adjacent (upperVertices S) l r)
    (onEdge : e ∈ segment ℝ l r) (outer : e ∈ frontier B)
    (inside : r ∈ interior B) (range : r.1 ≤ p.origin.1)
    (noSelected : ∀ d ∈ Q, p.origin.1 ≤ d.origin.1 ∨ d.origin.1 < e.1)
    (width : e.1 < r.1) :
    Nonempty (SlabWitness S T H e p.left) := by
  obtain ⟨c,he⟩ := PointCertificate.exists_at edge.2.1 inside
  subst r
  obtain ⟨d,hd,t,ht,ht'⟩ := maximal.2 c
  have overlap : p.left.1 ≤ c.right.1 := by
    rcases noSelected d hd with later | earlier
    · exact (left_mono later).trans (ht'.1.trans ht.2)
    · have column := interior_abscissa (convex_clippedRegion (convex_upperClosure T) H)
        d.inside c.inside ⟨earlier.le,width.le⟩
      have htight := c.left_after_crossing edge onEdge outer width column
      have lim := (d.exits_at_equality (chord_mem edge onEdge) outer).1 earlier
      exact (htight.not_ge (ht.1.trans (ht'.2.trans lim))).elim
  have clear := left_exit_above_incoming c p edge range ((leftTest_iff c p).mpr overlap)
  exact ⟨.boundaryLeft ⟨p.left,e,l,c.origin,edge,onEdge,outer,p.leftExit,clear⟩⟩

end DCH
