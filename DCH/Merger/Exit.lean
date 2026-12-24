module

public import DCH.Merger.Extent
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

/-! Geometric ray exits for the certificate definitions of §4.5. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

theorem Shortcut.convex_halfplane (h : Shortcut) : Convex ℝ h.halfplane := by
  intro x hx y hy a b ha hb hab
  change x.2 ≤ h.height x.1 at hx
  change y.2 ≤ h.height y.1 at hy
  change a*x.2+b*y.2 ≤ h.height (a*x.1+b*y.1)
  calc
    _ ≤ a*h.height x.1+b*h.height y.1 := add_le_add
      (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by
      unfold Shortcut.height
      linear_combination (h.left.2 - edgeSlope h.left h.right * h.left.1) * hab

theorem convex_clippedRegion {B : Set Point} (hB : Convex ℝ B) (H : Finset Shortcut) :
    Convex ℝ (clippedRegion B H) :=
  hB.inter (convex_iInter₂ fun h _ => h.convex_halfplane)

private theorem exists_greater_preimage {B : Set Point} {f : ℝ → Point} (hf : Continuous f)
    {a : ℝ} (h : f a ∈ interior B) : ∃ b > a, f b ∈ B := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_interior.preimage hf).mem_nhds (show a ∈ f ⁻¹' interior B from h)))
  refine ⟨a+ε/2, by linarith, interior_subset (hb ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq]
  rw [add_sub_cancel_left, abs_of_pos (by linarith : 0 < ε/2)]
  linarith

/-- The unique positive frontier crossing on any bounded ray from an interior
point of a closed convex region. The ray can be parameterized at any speed. -/
theorem ray_exit {B : Set Point} (hc : Convex ℝ B) (hclosed : IsClosed B)
    {f : ℝ → Point} (hf : Continuous f)
    (haff : ∀ u v t : ℝ, f ((1-t)*u+t*v) = AffineMap.lineMap (f u) (f v) t)
    (hzero : f 0 ∈ interior B) (hbounded : BddAbove {t : ℝ | 0 ≤ t ∧ f t ∈ B}) :
    ∃ a > 0, (∀ t ≥ 0, f t ∈ B ↔ t ≤ a) ∧ (∀ t ≥ 0, f t ∈ frontier B ↔ t = a) := by
  let K := Ici 0 ∩ f ⁻¹' B
  have h0 : 0 ∈ K := ⟨le_rfl, show f 0 ∈ B from interior_subset hzero⟩
  let a := sSup K
  have hmax : IsGreatest K a := (isClosed_Ici.inter (hclosed.preimage hf)).isGreatest_csSup
    ⟨0, h0⟩ hbounded
  obtain ⟨b,hb,hbm⟩ := exists_greater_preimage hf hzero
  have hpos := hb.trans_le (hmax.2 ⟨hb.le,hbm⟩)
  have hfront : f a ∈ frontier B := by
    refine ⟨subset_closure hmax.1.2, ?_⟩
    intro hin
    obtain ⟨x,hx,hxm⟩ := exists_greater_preimage hf hin
    exact hx.not_ge (hmax.2 ⟨(hpos.trans hx).le,hxm⟩)
  have hinside (t : ℝ) (ht : 0 ≤ t) (hta : t < a) : f t ∈ interior B := by
    rcases eq_or_lt_of_le ht with rfl | hpos'
    · exact hzero
    have he : t = (1 - t/a)*0+(t/a)*a := by field_simp; ring
    rw [he, haff]
    apply hc.openSegment_interior_self_subset_interior hzero hmax.1.2
    exact lineMap_mem_openSegment ℝ _ _ (show t/a ∈ Ioo 0 1 from ⟨div_pos hpos' hpos, (div_lt_one hpos).mpr hta⟩)
  refine ⟨a,hpos,fun t ht => ⟨fun hm => hmax.2 ⟨ht,hm⟩, fun ht' => ?_⟩,
    fun t ht => ⟨fun h => ?_, fun he => he ▸ hfront⟩⟩
  · rcases eq_or_lt_of_le ht' with rfl | ht'
    · exact hmax.1.2
    · exact interior_subset (hinside t ht ht')
  · apply le_antisymm (hmax.2 ⟨ht,hclosed.closure_eq ▸ h.1⟩)
    exact le_of_not_gt (fun hlt => h.2 (hinside t ht hlt))

theorem outer_bounds (S : Finset Point) :
    ∃ R : ℝ, ∀ q ∈ upperClosure S, -R ≤ q.1 ∧ q.1 ≤ R ∧ q.2 ≤ R := by
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he]
  let R := S.sup' hn fun p => max |p.1| p.2
  have h (p : Point) (hp : p ∈ S) : max |p.1| p.2 ≤ R := Finset.le_sup' (fun q : Point => max |q.1| q.2) hp
  refine ⟨R, fun q hq => ⟨VertexRays.closure_x_ge (fun p hp => (abs_le.mp ((le_max_left _ _).trans (h p hp))).1) hq,
    VertexRays.closure_x_le (fun p hp => (abs_le.mp ((le_max_left _ _).trans (h p hp))).2) hq, ?_⟩⟩
  have hy := dual_le_on_upperClosure (S := (↑S : Set Point)) (t := 0) (c := -R)
    (by intro p hp; simpa [dual] using (le_max_right |p.1| p.2).trans (h p hp)) q hq
  simpa [dual] using hy

namespace VertexRays

theorem exits {S p} (r : VertexRays S p) {T : Finset Point} {H : Finset Shortcut}
    (h : p ∈ interior (clippedRegion (upperClosure T) H)) :
    let B := clippedRegion (upperClosure T) H
    ∃ a > 0, ∃ b > 0,
      (∀ t ≥ 0, r.leftPoint t ∈ B ↔ t ≤ a) ∧ (∀ t ≥ 0, r.leftPoint t ∈ frontier B ↔ t = a) ∧
      (∀ t ≥ 0, r.rightPoint t ∈ B ↔ t ≤ b) ∧ (∀ t ≥ 0, r.rightPoint t ∈ frontier B ↔ t = b) := by
  let B := clippedRegion (upperClosure T) H
  have hc := convex_clippedRegion (convex_upperClosure T) H
  have hd : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter (fun h => isClosed_iInter (fun _ => h.halfplane_closed)))
  obtain ⟨R,hR⟩ := outer_bounds T
  have exit (f : ℝ → Point) (hf : Continuous f)
      (haff : ∀ u v t : ℝ, f ((1-t)*u+t*v) = AffineMap.lineMap (f u) (f v) t)
      (hz : f 0 = p) (hb : ∀ t ≥ 0, f t ∈ B → t ≤ |p.1|+|p.2|+R) :=
    ray_exit hc hd hf haff (hz ▸ h) ⟨_, fun t ht => hb t ht.1 ht.2⟩
  have hl := exit r.leftPoint (by change Continuous (fun a => r.leftPoint a); cases he : r.toRight <;> simp [leftPoint,he] <;> constructor <;> fun_prop)
    (by intro u v t; cases he : r.toRight <;> ext <;> simp [leftPoint,he,AffineMap.lineMap_apply_module] <;> ring)
    (by cases he : r.toRight <;> simp [leftPoint,he]) (by
      intro t _ hm
      have ⟨lx,_,hy⟩ := hR _ (mem_clippedRegion.mp hm).1
      cases he : r.toRight <;> simp [leftPoint,he] at lx hy <;>
        linarith [le_abs_self p.1, neg_le_abs p.2, abs_nonneg p.1, abs_nonneg p.2])
  have hr := exit r.rightPoint (by change Continuous (fun a => r.rightPoint a); cases he : r.toLeft <;> simp [rightPoint,he] <;> constructor <;> fun_prop)
    (by intro u v t; cases he : r.toLeft <;> ext <;> simp [rightPoint,he,AffineMap.lineMap_apply_module] <;> ring)
    (by cases he : r.toLeft <;> simp [rightPoint,he]) (by
      intro t _ hm
      have ⟨_,ux,hy⟩ := hR _ (mem_clippedRegion.mp hm).1
      cases he : r.toLeft <;> simp [rightPoint,he] at ux hy <;>
        linarith [neg_le_abs p.1, neg_le_abs p.2, abs_nonneg p.1, abs_nonneg p.2])
  obtain ⟨a,ha,hA,hA'⟩ := hl
  obtain ⟨b,hb,hB,hB'⟩ := hr
  exact ⟨a,ha,b,hb,hA,hA',hB,hB'⟩

theorem extent_eq_Icc {S p} (r : VertexRays S p) {B : Set Point} (hp : p ∈ interior B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ t ≥ 0, r.leftPoint t ∈ B ↔ t ≤ a)
    (hr : ∀ t ≥ 0, r.rightPoint t ∈ B ↔ t ≤ b) :
    PointExtent r B = Icc (r.leftPoint a).1 (r.rightPoint b).1 := by
  have le_left (t u : ℝ) (h : t ≤ u) : (r.leftPoint u).1 ≤ (r.leftPoint t).1 := by
    cases he : r.toRight <;> simp [leftPoint,he]
    linarith
  have le_right (t u : ℝ) (h : t ≤ u) : (r.rightPoint t).1 ≤ (r.rightPoint u).1 := by
    cases he : r.toLeft <;> simp [rightPoint,he,h]
  have hz : (r.leftPoint 0).1 = p.1 := by cases he : r.toRight <;> simp [leftPoint,he]
  have hz' : (r.rightPoint 0).1 = p.1 := by cases he : r.toLeft <;> simp [rightPoint,he]
  ext x
  constructor
  · rintro (rfl | ⟨_,⟨t,ht,rfl,hm⟩ | ⟨t,ht,rfl,hm⟩⟩)
    · exact ⟨(le_left 0 a ha).trans_eq hz, hz'.symm.trans_le (le_right 0 b hb)⟩
    · exact ⟨le_left t a ((hl t ht).mp hm), (le_left 0 t ht).trans
        ((hz.trans hz'.symm).trans_le (le_right 0 b hb))⟩
    · exact ⟨(le_left 0 a ha).trans ((hz.trans hz'.symm).trans_le (le_right 0 t ht)),
        le_right t b ((hr t ht).mp hm)⟩
  · rintro ⟨lx,xr⟩
    rcases lt_trichotomy x p.1 with lt | eq | gt
    · cases he : r.toRight with
      | none => simp [leftPoint,he] at lx; linarith
      | some k =>
        simp [leftPoint,he] at lx
        exact Or.inr ⟨hp, Or.inl ⟨p.1-x, by linarith, by simp [leftPoint,he],
          (hl _ (by linarith)).mpr (by linarith)⟩⟩
    · exact Or.inl eq
    · cases he : r.toLeft with
      | none => simp [rightPoint,he] at xr; linarith
      | some k =>
        simp [rightPoint,he] at xr
        exact Or.inr ⟨hp, Or.inr ⟨x-p.1, by linarith, by simp [rightPoint,he],
          (hr _ (by linarith)).mpr (by linarith)⟩⟩

/-- If the two actual exits remain on the new boundary, their uniquely
determined parameters and the entire selected extent stay fixed. -/
theorem retained_exits {S p} (r : VertexRays S p) {T U : Finset Point}
    {H K : Finset Shortcut}
    (hp : p ∈ interior (clippedRegion (upperClosure T) H))
    (hp' : p ∈ interior (clippedRegion (upperClosure U) K))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : r.leftPoint a ∈ frontier (clippedRegion (upperClosure T) H))
    (hr : r.rightPoint b ∈ frontier (clippedRegion (upperClosure T) H))
    (hl' : r.leftPoint a ∈ frontier (clippedRegion (upperClosure U) K))
    (hr' : r.rightPoint b ∈ frontier (clippedRegion (upperClosure U) K)) :
    PointExtent r (clippedRegion (upperClosure T) H) =
    PointExtent r (clippedRegion (upperClosure U) K) := by
  obtain ⟨a₁,_,b₁,_,hal,hfl,hbr,hfr⟩ := r.exits hp
  obtain ⟨a₂,_,b₂,_,hal',hfl',hbr',hfr'⟩ := r.exits hp'
  obtain rfl := (hfl a ha).mp hl
  obtain rfl := (hfr b hb).mp hr
  obtain rfl := (hfl' a ha).mp hl'
  obtain rfl := (hfr' b hb).mp hr'
  exact (r.extent_eq_Icc hp ha hb hal hbr).trans (r.extent_eq_Icc hp' ha hb hal' hbr').symm

end VertexRays
end DCH
