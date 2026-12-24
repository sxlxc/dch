module

public import DCH.Merger.Rays
import Mathlib.Tactic

/-! Geometric monotonicity of extents and shadows, §§4.5 and 5. The
abscissas of the portions of the two rays inside the opposite region
include the entire closed interval between their exits. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

/-- Outside (including on the boundary) the extent is the origin abscissa
alone. Inside, include all abscissas reached along the two rays. -/
def PointExtent {S p} (r : VertexRays S p) (B : Set Point) : Set ℝ :=
  {x | x = p.1 ∨ p ∈ interior B ∧
    ((∃ a ≥ 0, (r.leftPoint a).1 = x ∧ r.leftPoint a ∈ B) ∨
     (∃ b ≥ 0, (r.rightPoint b).1 = x ∧ r.rightPoint b ∈ B))}

/-- A left or right shadow of an interior origin, distinguished by a Boolean.
Both points must be interior candidates of this polarity. -/
def Shadow {S p q} (r : VertexRays S p) (s : VertexRays S q)
    (B : Set Point) (right : Bool) : Prop :=
  p ∈ interior B ∧ q ∈ interior B ∧
  (if right then p.1 < q.1 else q.1 < p.1) ∧ (PointExtent r B ∩ PointExtent s B).Nonempty

theorem clipped_below {S : Finset Point} {H : Finset Shortcut} {q : Point}
    (hq : q ∈ clippedRegion (upperClosure S) H) {x y : ℝ} (hx : x = q.1) (hy : y ≤ q.2) :
    (x,y) ∈ clippedRegion (upperClosure S) H := by
  obtain ⟨⟨z,hz,hconv⟩,hcuts⟩ := mem_clippedRegion.mp hq
  subst x
  exact mem_clippedRegion.mpr ⟨⟨z,hy.trans hz,hconv⟩, fun h hh => hy.trans (hcuts h hh)⟩

theorem clippedRegion_mono {A B : Set Point} (h : A ⊆ B) (H : Finset Shortcut) :
    clippedRegion A H ⊆ clippedRegion B H := inter_subset_inter_left _ h

/-- Paper Lemma 15. Both input hulls may shrink at once, with fixed opposite
cuts. The supporting directions of the surviving vertex are recomputed on
the updated input, including when it becomes an endpoint. -/
theorem extentAfterReplaceSubset {S S' T T' : Finset Point} {p : Point}
    (r : VertexRays S p) (s : VertexRays S' p) (H : Finset Shortcut)
    (hs : upperClosure S' ⊆ upperClosure S) (ht : upperClosure T' ⊆ upperClosure T) :
    PointExtent s (clippedRegion (upperClosure T') H) ⊆
    PointExtent r (clippedRegion (upperClosure T) H) := by
  have hB := clippedRegion_mono ht H
  intro x hx
  rcases hx with hx | ⟨hi,hl | hr⟩
  · exact Or.inl hx
  · obtain ⟨a,ha,hx,hm⟩ := hl
    cases hNew : s.toRight with
    | none =>
      exact Or.inl (by simpa [VertexRays.leftPoint, hNew] using hx.symm)
    | some u =>
      have hnew := s.rightEdge
      rw [hNew] at hnew
      obtain ⟨q,hq,hqx,hqu⟩ := hnew.1
      have hqold := hs (subset_upperClosure _ hq)
      cases hOld : r.toRight with
      | none =>
        have ho := r.rightEdge
        rw [hOld] at ho
        exact False.elim (hqx.not_ge (VertexRays.closure_x_le ho hqold))
      | some t =>
        have ho := r.rightEdge
        rw [hOld] at ho
        have hsl := (dual_le_right hqx t).mp (dual_le_on_upperClosure ho.2 q hqold)
        rw [hqu] at hsl
        refine Or.inr ⟨interior_mono hB hi, Or.inl ⟨a, ha, ?_, ?_⟩⟩
        · simpa [VertexRays.leftPoint, hOld, hNew] using hx
        · apply clipped_below (hB hm)
          · simp [VertexRays.leftPoint,hOld,hNew]
          · simp [VertexRays.leftPoint,hOld,hNew]
            linarith [mul_le_mul_of_nonneg_left hsl ha]
  · obtain ⟨b,hb,hx,hm⟩ := hr
    cases hNew : s.toLeft with
    | none =>
      exact Or.inl (by simpa [VertexRays.rightPoint, hNew] using hx.symm)
    | some u =>
      have hnew := s.leftEdge
      rw [hNew] at hnew
      obtain ⟨q,hq,hqx,hqu⟩ := hnew.1
      have hqold := hs (subset_upperClosure _ hq)
      cases hOld : r.toLeft with
      | none =>
        have ho := r.leftEdge
        rw [hOld] at ho
        exact False.elim (hqx.not_ge (VertexRays.closure_x_ge ho hqold))
      | some t =>
        have ho := r.leftEdge
        rw [hOld] at ho
        have hsl := (dual_le_left hqx t).mp (dual_le_on_upperClosure ho.2 q hqold)
        rw [hqu] at hsl
        refine Or.inr ⟨interior_mono hB hi, Or.inr ⟨b,hb,?_,?_⟩⟩
        · simpa [VertexRays.rightPoint,hOld,hNew] using hx
        · apply clipped_below (hB hm)
          · simp [VertexRays.rightPoint,hOld,hNew]
          · simp [VertexRays.rightPoint,hOld,hNew]
            exact mul_le_mul_of_nonneg_left hsl hb

/-- Paper Lemma 16 on surviving inputs. A fresh replacement input has no
extent in the prior version, as allowed in the second clause of the paper. -/
theorem shadowAfterReplaceSubset {S S' T T' : Finset Point} {p q : Point}
    (r : VertexRays S p) (s : VertexRays S' p) (u : VertexRays S q) (v : VertexRays S' q)
    (H : Finset Shortcut) (right : Bool)
    (hs : upperClosure S' ⊆ upperClosure S) (ht : upperClosure T' ⊆ upperClosure T)
    (h : Shadow s v (clippedRegion (upperClosure T') H) right) :
    Shadow r u (clippedRegion (upperClosure T) H) right := by
  obtain ⟨hp,hq,hdir,z,hz,hz'⟩ := h
  have hi := interior_mono (clippedRegion_mono ht H)
  exact ⟨hi hp, hi hq, hdir, z, extentAfterReplaceSubset r s H hs ht hz,
    extentAfterReplaceSubset u v H hs ht hz'⟩

end DCH
