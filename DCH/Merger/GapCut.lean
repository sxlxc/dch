module

public import DCH.Merger.Cut
import Mathlib.Tactic

/-! # Shortcuts through strict outer vertices of a certified slab

Convexity bounds the outer roof below by the slab chord. At an interior
strict outer vertex the inequality is strict, since equality would put the
vertex in the open segment between the slab ends. Interpolating two such
vertices leaves strict clearance for every type of slab witness.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set

theorem mem_openSegment_of_edgeHeight {a b q : Point} (lo : a.1 < q.1) (hi : q.1 < b.1)
    (height : q.2 = edgeHeight a b q.1) : q ∈ openSegment ℝ a b := by
  let u := (b.1-q.1)/(b.1-a.1)
  let v := (q.1-a.1)/(b.1-a.1)
  have den := sub_pos.mpr (lo.trans hi)
  have hu : 0 < u := div_pos (sub_pos.mpr hi) den
  have hv : 0 < v := div_pos (sub_pos.mpr lo) den
  have sum : u+v=1 := by dsimp [u,v]; field_simp; ring
  refine ⟨u,v,hu,hv,sum,Prod.ext ?_ ?_⟩
  · change u*a.1+v*b.1=q.1
    dsimp [u,v]
    field_simp
    ring
  · change u*a.2+v*b.2=q.2
    rw [height]
    dsimp [u,v,edgeHeight,edgeSlope]
    field_simp
    ring

/-- A strict vertex rises strictly above every chord between points of its
upper closure on opposite sides. -/
theorem upperVertex_strictly_above_chord {T : Finset Point} {a b q : Point}
    (hq : q ∈ upperVertices T) (ha : a ∈ upperClosure T) (hb : b ∈ upperClosure T)
    (left : a.1 < q.1) (right : q.1 < b.1) : edgeHeight a b q.1 < q.2 := by
  let z : Point := (q.1,edgeHeight a b q.1)
  have hz : z ∈ openSegment ℝ a b := mem_openSegment_of_edgeHeight left right rfl
  have inside := (convex_upperClosure T).segment_subset ha hb (openSegment_subset_segment ℝ _ _ hz)
  refine lt_of_le_of_ne (upperVertex_top hq inside) ?_
  intro eq
  have same : z = q := Prod.ext rfl eq
  have coinc := hq.2 ha hb (same ▸ hz)
  exact left.ne (congrArg Prod.fst coinc)

theorem SlabWitness.anchors {S T : Finset Point} {H : Finset Shortcut} {a b : Point}
    (w : SlabWitness S T H a b) : a ∈ upperClosure T ∧ b ∈ upperClosure T := by
  have contained {p : Point} (hp : p ∈ frontier (clippedRegion (upperClosure T) H)) : p ∈ upperClosure T :=
    (isClosed_upperClosure T).closure_eq ▸ closure_mono (inter_subset_left (t := ⋂ h ∈ H,h.halfplane)) hp.1
  cases w with
  | point c => exact ⟨contained c.leftExit,contained c.rightExit⟩
  | tangent c d _ => exact ⟨contained c.rightExit,contained d.leftExit⟩
  | boundaryRight g => exact ⟨contained g.selectedOnOuter,contained g.equalityOnOuter⟩
  | boundaryLeft g => exact ⟨contained g.equalityOnOuter,contained g.selectedOnOuter⟩
  | trivial _ _ _ _ _ _ _ ha hb => exact ⟨contained ha,contained hb⟩

  | pastRight _ _ ha hb _ _ | pastLeft _ _ ha hb _ _ => exact ⟨contained ha,contained hb⟩

/-- Strictly interior defining input vertices give a conservative shortcut in
point, tangent, boundary and trivial slabs, including tangencies at the
markers themselves. -/
theorem Shortcut.in_certified_slab {S T : Finset Point} {H : Finset Shortcut} {a b : Point}
    (w : SlabWitness S T H a b) (h : Shortcut)
    (hl : h.left ∈ upperVertices T) (hr : h.right ∈ upperVertices T)
    (left : a.1 < h.left.1) (right : h.right.1 < b.1) :
    h.Local (upperClosure S) (upperClosure T) := by
  obtain ⟨ha,hb⟩ := w.anchors
  have h₁ := upperVertex_strictly_above_chord hl ha hb left (h.ordered.trans right)
  have h₂ := upperVertex_strictly_above_chord hr ha hb (left.trans h.ordered) right
  let m := edgeSlope a b
  let k := a.2 - m*a.1
  have affine (x : ℝ) : edgeHeight a b x = m*x+k := by dsimp [m,k,edgeHeight]; ring
  rw [affine] at h₁ h₂
  let eps := min (h.left.2-(m*h.left.1+k)) (h.right.2-(m*h.right.1+k))
  have pos : 0 < eps := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  have epsL : eps ≤ h.left.2-(m*h.left.1+k) := min_le_left ..
  have epsR : eps ≤ h.right.2-(m*h.right.1+k) := min_le_right ..
  have liftL : m*h.left.1+(k+eps) ≤ h.left.2 := by linarith
  have liftR : m*h.right.1+(k+eps) ≤ h.right.2 := by linarith
  apply h.local_of_clear hl hr
  intro p hp hx
  have bound := chordInCertificateSlab w hp ((left.trans h.ordered).trans right)
    ⟨left.le.trans hx.1,hx.2.trans right.le⟩
  rw [affine] at bound
  have lift := edgeHeight_ge_in_slab h.ordered liftL liftR hx
  change p.2 < edgeHeight h.left h.right p.1
  linarith

end DCH
