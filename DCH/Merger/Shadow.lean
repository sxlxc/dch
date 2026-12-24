module

public import DCH.Merger.Hits
import Mathlib.Tactic

/-! Constant-size shadow tests from the origin and stored ray exits (§4.5).
All inequalities allow overlap at the boundary of the intervals. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

namespace PointCertificate
variable {S T : Finset Point} {H : Finset Shortcut}

/-- Ordered inner vertices have ordered right exits. If two right rays are
sampled to the right of the later origin, the earlier ray lies above it. -/
theorem right_exit_mono (c d : PointCertificate S T H) (hcd : c.origin.1 < d.origin.1) :
    c.right.1 ≤ d.right.1 := by
  have hc := c.rays.leftEdge
  have hd := d.rays.leftEdge
  have hcS := upperVertices_subset _ c.rays.vertex
  have hdS := upperVertices_subset _ d.rays.vertex
  rcases le_total c.right.1 d.origin.1 with he | he
  · exact he.trans d.origin_mem.2
  cases hL : c.rays.toLeft with
  | none =>
    simp [right,VertexRays.rightPoint,hL] at he
    linarith
  | some u =>
    rw [hL] at hc
    cases hR : d.rays.toLeft with
    | none =>
      rw [hR] at hd
      exact False.elim (hcd.not_ge (hd _ hcS))
    | some v =>
      rw [hR] at hd
      have hu := (dual_le_right hcd u).mp (hc.2 _ hdS)
      have hv := (dual_le_left hcd v).mp (hd.2 _ hcS)
      have hbase := hc.2 _ hdS
      unfold dual at hbase
      let t := c.right.1 - d.origin.1
      have ht : 0 ≤ t := sub_nonneg.mpr he
      have old := c.rightExit.1
      have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
        (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
      have hnear : d.rays.rightPoint t ∈ clippedRegion (upperClosure T) H := by
        apply clipped_below (q := c.right) (closed.closure_eq ▸ old)
        · simp [VertexRays.rightPoint,hR,t]
        · have hm := mul_nonneg ht (sub_nonneg.mpr (hv.trans hu))
          simp [right,VertexRays.rightPoint,hL,t] at hm
          simp [right,VertexRays.rightPoint,hL,hR,t]
          linarith
      have hm := d.extent_eq
      have inB : (d.rays.rightPoint t).1 ∈ PointExtent d.rays (clippedRegion (upperClosure T) H) :=
        Or.inr ⟨d.inside,Or.inr ⟨t,ht,rfl,hnear⟩⟩
      rw [hm] at inB
      simpa [VertexRays.rightPoint,hR,t] using inB.2

/-- The reflected ordering of left exits. -/
theorem left_exit_mono (c d : PointCertificate S T H) (hcd : c.origin.1 < d.origin.1) :
    c.left.1 ≤ d.left.1 := by
  have hc := c.rays.rightEdge
  have hd := d.rays.rightEdge
  have hcS := upperVertices_subset _ c.rays.vertex
  have hdS := upperVertices_subset _ d.rays.vertex
  rcases le_total c.origin.1 d.left.1 with he | he
  · exact c.origin_mem.1.trans he
  cases hR : d.rays.toRight with
  | none =>
    simp [left,VertexRays.leftPoint,hR] at he
    linarith
  | some v =>
    rw [hR] at hd
    cases hL : c.rays.toRight with
    | none =>
      rw [hL] at hc
      exact False.elim (hcd.not_ge (hc _ hdS))
    | some u =>
      rw [hL] at hc
      have hu := (dual_le_right hcd u).mp (hc.2 _ hdS)
      have hv := (dual_le_left hcd v).mp (hd.2 _ hcS)
      have hbase := hd.2 _ hcS
      unfold dual at hbase
      let t := c.origin.1-d.left.1
      have ht : 0 ≤ t := sub_nonneg.mpr he
      have old := d.leftExit.1
      have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
        (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
      have hnear : c.rays.leftPoint t ∈ clippedRegion (upperClosure T) H := by
        apply clipped_below (q := d.left) (closed.closure_eq ▸ old)
        · simp [VertexRays.leftPoint,hL,t]
        · have hm := mul_nonneg ht (sub_nonneg.mpr (hv.trans hu))
          simp [left,VertexRays.leftPoint,hR,t] at hm
          simp [left,VertexRays.leftPoint,hL,hR,t]
          linarith
      have inB : (c.rays.leftPoint t).1 ∈ PointExtent c.rays (clippedRegion (upperClosure T) H) :=
        Or.inr ⟨c.inside,Or.inl ⟨t,ht,rfl,hnear⟩⟩
      rw [c.extent_eq] at inB
      simpa [VertexRays.leftPoint,hL,t] using inB.1

theorem right_shadow_iff (c d : PointCertificate S T H) (h : c.origin.1 < d.origin.1) :
    Shadow c.rays d.rays (clippedRegion (upperClosure T) H) true ↔ d.left.1 ≤ c.right.1 := by
  constructor
  · rintro ⟨_,_,_,x,hx,hx'⟩
    rw [c.extent_eq] at hx
    rw [d.extent_eq] at hx'
    exact hx'.1.trans hx.2
  · intro he
    refine ⟨c.inside,d.inside,h,d.left.1,?_,?_⟩
    · rw [c.extent_eq]; exact ⟨c.left_exit_mono d h,he⟩
    · rw [d.extent_eq]; exact ⟨le_rfl,d.origin_mem.1.trans d.origin_mem.2⟩

theorem left_shadow_iff (c d : PointCertificate S T H) (h : c.origin.1 < d.origin.1) :
    Shadow d.rays c.rays (clippedRegion (upperClosure T) H) false ↔ d.left.1 ≤ c.right.1 := by
  rw [← c.right_shadow_iff d h]
  simp [Shadow, inter_comm, c.inside, d.inside]

end PointCertificate

/-- Right shadows are prefixes and left shadows are suffixes among the
eligible interior vertices, continuously across ties of ray exits. -/
theorem shadow_prefix_suffix {S T : Finset Point} {H : Finset Shortcut}
    (c d e : PointCertificate S T H) (hcd : c.origin.1 < d.origin.1)
    (hde : d.origin.1 < e.origin.1) :
    let B := clippedRegion (upperClosure T) H
    (Shadow c.rays e.rays B true → Shadow c.rays d.rays B true) ∧
    (Shadow e.rays c.rays B false → Shadow e.rays d.rays B false) := by
  constructor
  · intro hs
    exact (c.right_shadow_iff d hcd).mpr
      ((d.left_exit_mono e hde).trans ((c.right_shadow_iff e (hcd.trans hde)).mp hs))
  · intro hs
    exact (d.left_shadow_iff e hde).mpr
      (((c.left_shadow_iff e (hcd.trans hde)).mp hs).trans (c.right_exit_mono d hcd))

end DCH
