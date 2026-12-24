module

public import DCH.Merger.SiteColors
import Mathlib.Tactic

/-! Shadow-test monotonicity for unclassified splitter records when a
selected ray exit retracts. This includes records now above the facing
chain, which need not have point certificates of their own. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

variable {S T V : Finset Point} {H K : Finset Shortcut}

private theorem extend_clear {b slope t u : ℝ} (anchor : b ≤ 0) (positive : 0 < t)
    (inward : t ≤ u) (hit : 0 ≤ b+t*slope) : 0 ≤ b+u*slope := by
  have prod : 0 ≤ t*slope := by linarith
  have m : 0 ≤ slope := nonneg_of_mul_nonneg_right prod positive
  linarith [mul_le_mul_of_nonneg_right inward m]

private theorem support {v : Point} {m : ℝ} (ok : m ∈ Envelope.activity S v) {p : Point} (hp : p ∈ S) :
    p.2 ≤ v.2 + m*(p.1-v.1) := by
  have h := ok p hp
  unfold dual at h
  linarith

theorem rightTest_retract {p a : Point} (r : VertexRays S p) (candidate : VertexRays S a)
    {t u : ℝ} (pos : 0 < t) (order : t ≤ u) :
    rightShadowTest candidate (r.rightPoint t) → rightShadowTest candidate (r.rightPoint u) := by
  rintro (column | ⟨m,hm,clear⟩)
  · left
    cases slope : r.toLeft <;> simp [VertexRays.rightPoint,slope] at column ⊢ <;> linarith
  · right
    refine ⟨m,hm,?_⟩
    have c := candidate.rightEdge
    rw [hm] at c
    have anchor := support c.2 (upperVertices_subset _ r.vertex)
    cases slope : r.toLeft with
    | none => simp only [VertexRays.rightPoint,slope] at clear ⊢; linarith
    | some k =>
      simp only [VertexRays.rightPoint,slope] at clear ⊢
      have h := extend_clear (b := p.2-(a.2+m*(p.1-a.1))) (slope := k-m) (by linarith) pos order (by linarith)
      linarith

theorem leftTest_retract {p a : Point} (r : VertexRays S p) (candidate : VertexRays S a)
    {t u : ℝ} (pos : 0 < t) (order : t ≤ u) :
    leftShadowTest candidate (r.leftPoint t) → leftShadowTest candidate (r.leftPoint u) := by
  rintro (column | ⟨m,hm,clear⟩)
  · left
    cases slope : r.toRight <;> simp [VertexRays.leftPoint,slope] at column ⊢ <;> linarith
  · right
    refine ⟨m,hm,?_⟩
    have c := candidate.leftEdge
    rw [hm] at c
    have anchor := support c.2 (upperVertices_subset _ r.vertex)
    cases slope : r.toRight with
    | none => simp only [VertexRays.leftPoint,slope] at clear ⊢; linarith
    | some k =>
      simp only [VertexRays.leftPoint,slope] at clear ⊢
      have h := extend_clear (b := p.2-(a.2+m*(p.1-a.1))) (slope := m-k) (by linarith) pos order (by linarith)
      linarith

/-- Both new exit times lie before the corresponding old times. Applying
the constant-neighbor tests to a candidate can therefore only lose colors. -/
theorem retracted_shadows_of_mem (old : PointCertificate S T H) (now : PointCertificate S V K)
    (origin : old.origin = now.origin) (left : now.left ∈ clippedRegion (upperClosure T) H)
    (right : now.right ∈ clippedRegion (upperClosure T) H) {a : Point} (candidate : VertexRays S a) :
    (rightShadowTest candidate now.right → rightShadowTest candidate old.right) ∧
    (leftShadowTest candidate now.left → leftShadowTest candidate old.left) := by
  obtain ⟨sr,sl⟩ := now.rays.directions_congr old.rays origin.symm
  have eqL (t : ℝ) : now.rays.leftPoint t = old.rays.leftPoint t := by simp [VertexRays.leftPoint,sr,←origin]
  have eqR (t : ℝ) : now.rays.rightPoint t = old.rays.rightPoint t := by simp [VertexRays.rightPoint,sl,←origin]
  obtain ⟨_,_,_,_,leftIn,leftAt,rightIn,rightAt⟩ := old.rays.exits old.inside
  have l := (leftIn now.leftTime now.leftPos.le).mp (eqL _ ▸ left)
  have r := (rightIn now.rightTime now.rightPos.le).mp (eqR _ ▸ right)
  rw [←(leftAt _ old.leftPos.le).mp old.leftExit] at l
  rw [←(rightAt _ old.rightPos.le).mp old.rightExit] at r
  rw [PointCertificate.right,eqR,PointCertificate.left,eqL]
  exact ⟨rightTest_retract old.rays candidate now.rightPos r,leftTest_retract old.rays candidate now.leftPos l⟩

theorem replacement_shrinks_tests (old : PointCertificate S T H) (now : PointCertificate S V K)
    (origin : old.origin = now.origin) (shrunk : clippedRegion (upperClosure V) K ⊆ clippedRegion (upperClosure T) H)
    {a : Point} (candidate : VertexRays S a) :
    (rightShadowTest candidate now.right → rightShadowTest candidate old.right) ∧
    (leftShadowTest candidate now.left → leftShadowTest candidate old.left) := by
  have mem {z : Point} (front : z ∈ frontier (clippedRegion (upperClosure V) K)) :
      z ∈ clippedRegion (upperClosure T) H := shrunk ((show IsClosed (clippedRegion (upperClosure V) K) from
      (isClosed_upperClosure V).inter (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)).closure_eq ▸ front.1)
  exact retracted_shadows_of_mem old now origin (mem now.leftExit) (mem now.rightExit) candidate

end DCH
