module

public import DCH.Merger.ShadowTest
public import DCH.Geometry.Edges
import Mathlib.Tactic

/-! Ordinary gap witnesses between selected interior points (§4.6). -/

@[expose] public section
noncomputable section
namespace DCH
open Set

/-- An ordinary tangent certificate has a consecutive supporting edge on the
inner hull. This line meets both selected rays within their retained segments. -/
structure TangentGap {S T : Finset Point} {H : Finset Shortcut}
    (p q : PointCertificate S T H) where
  c : Point
  d : Point
  edge : Adjacent (upperVertices S) c d
  leftClear : edgeHeight c d p.right.1 ≤ p.right.2
  rightClear : edgeHeight c d q.left.1 ≤ q.left.2
  leftTime : ℝ
  rightTime : ℝ
  leftBounds : 0 ≤ leftTime ∧ leftTime ≤ p.rightTime
  rightBounds : 0 ≤ rightTime ∧ rightTime ≤ q.leftTime
  leftHit : (p.rays.rightPoint leftTime).2 = edgeHeight c d (p.rays.rightPoint leftTime).1
  rightHit : (q.rays.leftPoint rightTime).2 = edgeHeight c d (q.rays.leftPoint rightTime).1

/-- A consecutive edge realizes the unique outgoing support slope. -/
theorem VertexRays.right_of_adjacent {S : Finset Point} {c d : Point}
    (r : VertexRays S c) (e : Adjacent (upperVertices S) c d) :
    r.toRight = some (edgeSlope c d) := by
  have hds := e.2.1
  have hx := e.2.2.1
  have hr := r.rightEdge
  have hds' := upperVertices_subset _ hds
  cases he : r.toRight with
  | none =>
    rw [he] at hr
    exact False.elim (hx.not_ge (hr _ hds'))
  | some t =>
    rw [he] at hr
    obtain ⟨z,hz,hzx,hzt⟩ := hr.1
    apply congrArg some
    apply le_antisymm _ ((dual_le_right hx _).mp (hr.2 _ hds'))
    rw [←hzt]
    apply (dual_le_right hzx _).mp
    exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support e z (subset_upperClosure _ hz))

/-- A consecutive edge realizes the unique incoming support slope. -/
theorem VertexRays.left_of_adjacent {S : Finset Point} {c d : Point}
    (r : VertexRays S d) (e : Adjacent (upperVertices S) c d) :
    r.toLeft = some (edgeSlope c d) := by
  have hr := r.leftEdge
  have hcs := upperVertices_subset _ e.1
  have hx := e.2.2.1
  cases he : r.toLeft with
  | none =>
    rw [he] at hr
    exact False.elim (hx.not_ge (hr _ hcs))
  | some t =>
    rw [he] at hr
    obtain ⟨z,hz,hzx,hzt⟩ := hr.1
    apply congrArg some
    apply le_antisymm ((dual_le_left hx _).mp (hr.2 _ hcs)) _
    rw [←hzt]
    apply (dual_le_left hzx _).mp
    rw [←dual_eq_slope hx]
    exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support e z (subset_upperClosure _ hz))

private theorem segment_line_intersection {f : ℝ → Point} {M : ℝ} (hM : 0 ≤ M)
    {c d : Point} (hf : Continuous f)
    (h₀ : (f 0).2 ≤ edgeHeight c d (f 0).1)
    (h₁ : edgeHeight c d (f M).1 ≤ (f M).2) :
    ∃ t ∈ Icc 0 M, (f t).2 = edgeHeight c d (f t).1 := by
  let g := fun t => (f t).2 - edgeHeight c d (f t).1
  have hg : Continuous g := by unfold g edgeHeight; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hM hg.continuousOn
    (show 0 ∈ Icc (g 0) (g M) from ⟨sub_nonpos.mpr h₀, sub_nonneg.mpr h₁⟩)
  exact ⟨t, ht, sub_eq_zero.mp he⟩

/-- If the two ends of one inner edge are known to pass each facing ray,
the edge supplies the two actual tangent witnesses. -/
theorem tangentGap_of_above {S T : Finset Point} {H : Finset Shortcut}
    (p q : PointCertificate S T H) {c d : Point} (edge : Adjacent (upperVertices S) c d)
    (hl : edgeHeight c d p.right.1 ≤ p.right.2)
    (hr : edgeHeight c d q.left.1 ≤ q.left.2) : Nonempty (TangentGap p q) := by
  have cl : Continuous p.rays.rightPoint := by
    change Continuous (fun a => p.rays.rightPoint a)
    cases he : p.rays.toLeft <;> simp [VertexRays.rightPoint,he] <;> constructor <;> fun_prop
  have cr : Continuous q.rays.leftPoint := by
    change Continuous (fun a => q.rays.leftPoint a)
    cases he : q.rays.toRight <;> simp [VertexRays.leftPoint,he] <;> constructor <;> fun_prop
  have hpl := upperEdge_support edge p.origin p.rays.vertex.1
  have hqr := upperEdge_support edge q.origin q.rays.vertex.1
  have hp₀ : p.rays.rightPoint 0 = p.origin := by
    cases he : p.rays.toLeft <;> simp [VertexRays.rightPoint,he]
  have hq₀ : q.rays.leftPoint 0 = q.origin := by
    cases he : q.rays.toRight <;> simp [VertexRays.leftPoint,he]
  obtain ⟨a,ha,he⟩ := segment_line_intersection p.rightPos.le cl (by rw [hp₀]; exact hpl) hl
  obtain ⟨b,hb,hf⟩ := segment_line_intersection q.leftPos.le cr (by rw [hq₀]; exact hqr) hr
  exact ⟨⟨c,d,edge,hl,hr,a,b,ha,hb,he,hf⟩⟩

private theorem edgeHeight_anchor {c d : Point} (hx : c.1 < d.1) (x : ℝ) :
    edgeHeight c d x = d.2+edgeSlope c d*(x-d.1) := by
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr hx).ne']
  ring

/-- A candidate in a right shadow has its outgoing support below the exit,
also when the exit is horizontally past the candidate. -/
theorem right_exit_above_outgoing_ray {S T : Finset Point} {H : Finset Shortcut}
    (p : PointCertificate S T H) {c d : Point} (ray : VertexRays S c) (e : Adjacent (upperVertices S) c d)
    (hpc : p.origin.1 ≤ c.1) (hs : rightShadowTest ray p.right) :
    edgeHeight c d p.right.1 ≤ p.right.2 := by
  rcases hs with hx | ⟨m,hm,he⟩
  · have hp := p.rays.leftEdge
    cases hu : p.rays.toLeft with
    | none =>
      simp [PointCertificate.right,VertexRays.rightPoint,hu] at hx
      have heq : p.origin=c :=
        upperVertex_x_injective p.rays.vertex ray.vertex (hpc.antisymm hx)
      simp [PointCertificate.right,VertexRays.rightPoint,hu,heq,edgeHeight,p.rightPos.le]
    | some u =>
      rw [hu] at hp
      have h₁ := hp.2 _ (upperVertices_subset _ ray.vertex)
      have h₂ := hp.2 _ (upperVertices_subset _ e.2.1)
      have h₃ := (ray.right_of_adjacent e)
      have hc := ray.rightEdge
      rw [h₃] at hc
      rcases eq_or_lt_of_le hpc with eq | lt
      · have heq := upperVertex_x_injective p.rays.vertex ray.vertex eq
        have hsk := (dual_le_right (heq ▸ e.2.2.1) u).mp h₂
        rw [heq] at hsk
        simp [PointCertificate.right,VertexRays.rightPoint,hu,heq,edgeHeight]
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hsk p.rightPos.le
      · have hu' := (dual_le_right lt u).mp h₁
        have hm := (dual_le_left lt _).mp (hc.2 _ (upperVertices_subset _ p.rays.vertex))
        have hpz : 0 ≤ p.right.1-c.1 := sub_nonneg.mpr hx
        have hprod := mul_nonneg hpz (sub_nonneg.mpr (hm.trans hu'))
        simp [PointCertificate.right,VertexRays.rightPoint,hu] at hprod ⊢
        unfold dual at h₁
        unfold edgeHeight
        linarith
  · rw [ray.right_of_adjacent e] at hm
    rw [←Option.some.inj hm] at he
    exact he

theorem right_exit_above_outgoing {S T : Finset Point} {H : Finset Shortcut}
    (p c : PointCertificate S T H) {d : Point} (e : Adjacent (upperVertices S) c.origin d)
    (hpc : p.origin.1 ≤ c.origin.1) (hs : rightShadowTest c.rays p.right) :
    edgeHeight c.origin d p.right.1 ≤ p.right.2 :=
  right_exit_above_outgoing_ray p c.rays e hpc hs

/-- Reflected incoming-edge comparison. -/
theorem left_exit_above_incoming_ray {S T : Finset Point} {H : Finset Shortcut}
    {c d : Point} (ray : VertexRays S d) (q : PointCertificate S T H) (e : Adjacent (upperVertices S) c d)
    (hdq : d.1 ≤ q.origin.1) (hs : leftShadowTest ray q.left) :
    edgeHeight c d q.left.1 ≤ q.left.2 := by
  rw [edgeHeight_anchor e.2.2.1]
  rcases hs with hx | ⟨m,hm,he⟩
  · have hq := q.rays.rightEdge
    cases hv : q.rays.toRight with
    | none =>
      simp [PointCertificate.left,VertexRays.leftPoint,hv] at hx
      have heq := upperVertex_x_injective ray.vertex q.rays.vertex (hdq.antisymm hx)
      simp [PointCertificate.left,VertexRays.leftPoint,hv,heq,q.leftPos.le]
    | some v =>
      rw [hv] at hq
      have h₁ := hq.2 _ (upperVertices_subset _ ray.vertex)
      have h₂ := hq.2 _ (upperVertices_subset _ e.1)
      have h₃ := ray.left_of_adjacent e
      have hd := ray.leftEdge
      rw [h₃] at hd
      rcases eq_or_lt_of_le hdq with eq | lt
      · have heq := upperVertex_x_injective ray.vertex q.rays.vertex eq
        have hsk := (dual_le_left (heq ▸ e.2.2.1) v).mp h₂
        rw [←heq] at hsk
        simp [PointCertificate.left,VertexRays.leftPoint,hv,←heq]
        nlinarith [mul_nonneg q.leftPos.le (sub_nonneg.mpr hsk)]
      · have hv' := (dual_le_left lt v).mp h₁
        have hm := (dual_le_right lt _).mp (hd.2 _ (upperVertices_subset _ q.rays.vertex))
        have hqz := sub_nonneg.mpr hx
        have hprod := mul_nonneg hqz (sub_nonneg.mpr (hv'.trans hm))
        simp [PointCertificate.left,VertexRays.leftPoint,hv] at hprod ⊢
        unfold dual at h₁
        linarith
  · rw [ray.left_of_adjacent e] at hm
    rw [←Option.some.inj hm] at he
    exact he

theorem left_exit_above_incoming {S T : Finset Point} {H : Finset Shortcut}
    (d q : PointCertificate S T H) {c : Point} (e : Adjacent (upperVertices S) c d.origin)
    (hdq : d.origin.1 ≤ q.origin.1) (hs : leftShadowTest d.rays q.left) :
    edgeHeight c d.origin q.left.1 ≤ q.left.2 :=
  left_exit_above_incoming_ray d.rays q e hdq hs

/-- The ordinary gap arising at a red-to-blue transition in the protected
interval search (§4.6). The endpoints themselves may be transition indices. -/
theorem tangentGap_of_transition {S T : Finset Point} {H : Finset Shortcut}
    (p c d q : PointCertificate S T H) (e : Adjacent (upperVertices S) c.origin d.origin)
    (hpc : p.origin.1 ≤ c.origin.1) (hdq : d.origin.1 ≤ q.origin.1)
    (hs : rightShadowTest c.rays p.right) (ht : leftShadowTest d.rays q.left) :
    Nonempty (TangentGap p q) :=
  tangentGap_of_above p q e (right_exit_above_outgoing p c e hpc hs)
    (left_exit_above_incoming d q e hdq ht)

end DCH
