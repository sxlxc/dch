module

public import DCH.Merger.Shadow
import Mathlib.Tactic

/-! Constant-time line and segment tests for shadow membership (§4.5).
The unselected candidate's exit coordinates never enter the predicate. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

/-- Test the candidate's left-facing incident line against the selected
right exit. If the exit already reaches the candidate abscissa, no line
comparison is needed. -/
def rightShadowTest {S p} (candidate : VertexRays S p) (exit : Point) : Prop :=
  p.1 ≤ exit.1 ∨ ∃ m, candidate.toRight = some m ∧ p.2+m*(exit.1-p.1) ≤ exit.2

def leftShadowTest {S p} (candidate : VertexRays S p) (exit : Point) : Prop :=
  exit.1 ≤ p.1 ∨ ∃ m, candidate.toLeft = some m ∧ p.2+m*(exit.1-p.1) ≤ exit.2

theorem frontier_top_at_interior_abscissa {T : Finset Point} {H : Finset Shortcut} {x y : ℝ}
    (hy : (x,y) ∈ frontier (clippedRegion (upperClosure T) H))
    (hin : ∃ q ∈ interior (clippedRegion (upperClosure T) H), q.1 = x)
    {z : ℝ} (hz : (x,z) ∈ clippedRegion (upperClosure T) H) : z ≤ y := by
  by_contra! hlt
  obtain ⟨q,hq,hqx⟩ := hin
  have below (a : ℝ) (ha : 0 ≤ a) : (q.1,q.2-a) ∈ interior (clippedRegion (upperClosure T) H) := by
    let f := fun p : Point => (p.1,p.2+a)
    have hf : Continuous f := by dsimp [f]; fun_prop
    apply mem_interior.mpr
    refine ⟨f ⁻¹' interior (clippedRegion (upperClosure T) H), ?_, isOpen_interior.preimage hf, ?_⟩
    · intro p hp
      have mem : f p ∈ clippedRegion (upperClosure T) H := interior_subset hp
      exact clipped_below mem rfl (by change p.2 ≤ p.2+a; linarith)
    · simpa [f] using hq
  let w := min q.2 y - 1
  have hw : w < y := by dsimp [w]; linarith [min_le_right q.2 y]
  have hw' : w ≤ q.2 := by dsimp [w]; linarith [min_le_left q.2 y]
  have hwI := below (q.2-w) (by linarith)
  rw [sub_sub_cancel] at hwI
  rw [hqx] at hwI
  let a := (z-y)/(z-w)
  let b := (y-w)/(z-w)
  have den := sub_pos.mpr (hw.trans hlt)
  have ha : 0 < a := div_pos (sub_pos.mpr hlt) den
  have hb : 0 < b := div_pos (sub_pos.mpr hw) den
  have hab : a+b = 1 := by dsimp [a,b]; field_simp; ring
  have he : a*w+b*z = y := by dsimp [a,b]; field_simp; ring
  apply hy.2
  apply (convex_clippedRegion (convex_upperClosure T) H).openSegment_interior_self_subset_interior hwI hz
  exact ⟨a,b,ha,hb,hab,Prod.ext (by change a*x+b*x=x; rw [←add_mul,hab,one_mul]) he⟩

theorem interior_abscissa {B : Set Point} (hc : Convex ℝ B) {p q : Point} {x : ℝ}
    (hp : p ∈ interior B) (hq : q ∈ interior B) (hx : x ∈ Icc p.1 q.1) :
    ∃ z ∈ interior B, z.1 = x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hl
  · exact ⟨p,hp,rfl⟩
  have den := sub_pos.mpr (hl.trans_le hx.2)
  let a := (q.1-x)/(q.1-p.1)
  let b := (x-p.1)/(q.1-p.1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) den.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl.le) den.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  exact ⟨a • p + b • q,hc.interior hp hq ha hb hab,by change a*p.1+b*q.1=x; dsimp [a,b]; field_simp; ring⟩

private theorem frontier_mem {T : Finset Point} {H : Finset Shortcut} {p : Point}
    (h : p ∈ frontier (clippedRegion (upperClosure T) H)) : p ∈ clippedRegion (upperClosure T) H :=
  (show IsClosed (clippedRegion (upperClosure T) H) from (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)).closure_eq ▸ h.1

theorem rightTest_iff {S T : Finset Point} {H : Finset Shortcut}
    (c d : PointCertificate S T H) :
    rightShadowTest d.rays c.right ↔ d.left.1 ≤ c.right.1 := by
  by_cases hx : d.origin.1 ≤ c.right.1
  · exact iff_of_true (Or.inl hx) (d.origin_mem.1.trans hx)
  have inside := interior_abscissa (convex_clippedRegion (convex_upperClosure T) H)
    c.inside d.inside ⟨c.origin_mem.2, (le_of_lt (lt_of_not_ge hx))⟩
  cases hR : d.rays.toRight with
  | none => simp [rightShadowTest,PointCertificate.left,VertexRays.leftPoint,hR,hx]
  | some m =>
    let t := d.origin.1-c.right.1
    have ht : 0 ≤ t := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hx))
    have he : d.rays.leftPoint t = (c.right.1,d.origin.2+m*(c.right.1-d.origin.1)) := by
      ext <;> simp [VertexRays.leftPoint,hR,t]
      ring
    obtain ⟨a,_,_,_,hda,hda',_⟩ := d.rays.exits d.inside
    have htime := (hda' _ d.leftPos.le).mp d.leftExit
    rw [←htime] at hda
    simp only [rightShadowTest, hx, false_or, hR, Option.some.injEq, exists_eq_left',
      PointCertificate.left, VertexRays.leftPoint]
    change _ ↔ d.origin.1-d.leftTime ≤ c.right.1
    constructor
    · intro h
      have hm : d.rays.leftPoint t ∈ clippedRegion (upperClosure T) H := by
        rw [he]
        exact clipped_below (frontier_mem c.rightExit) rfl h
      have hh := (hda t ht).mp hm
      dsimp [t] at hh
      linarith
    · intro h
      have hm := (hda t ht).mpr (by dsimp [t]; linarith)
      rw [he] at hm
      exact frontier_top_at_interior_abscissa c.rightExit inside hm

theorem leftTest_iff {S T : Finset Point} {H : Finset Shortcut}
    (c d : PointCertificate S T H) :
    leftShadowTest c.rays d.left ↔ d.left.1 ≤ c.right.1 := by
  by_cases hx : d.left.1 ≤ c.origin.1
  · exact iff_of_true (Or.inl hx) (hx.trans c.origin_mem.2)
  have inside := interior_abscissa (convex_clippedRegion (convex_upperClosure T) H)
    c.inside d.inside ⟨(le_of_lt (lt_of_not_ge hx)),d.origin_mem.1⟩
  cases hL : c.rays.toLeft with
  | none => simp [leftShadowTest,PointCertificate.right,VertexRays.rightPoint,hL,hx]
  | some m =>
    let t := d.left.1-c.origin.1
    have ht : 0 ≤ t := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hx))
    have he : c.rays.rightPoint t = (d.left.1,c.origin.2+m*(d.left.1-c.origin.1)) := by
      ext <;> simp [VertexRays.rightPoint,hL,t]
      ring
    obtain ⟨_,_,b,_,_,_,hdb,hdb'⟩ := c.rays.exits c.inside
    have htime := (hdb' _ c.rightPos.le).mp c.rightExit
    rw [←htime] at hdb
    simp only [leftShadowTest, hx, false_or, hL, Option.some.injEq, exists_eq_left',
      PointCertificate.right, VertexRays.rightPoint]
    change _ ↔ d.left.1 ≤ c.origin.1+c.rightTime
    constructor
    · intro h
      have hm : c.rays.rightPoint t ∈ clippedRegion (upperClosure T) H := by
        rw [he]
        exact clipped_below (frontier_mem d.leftExit) rfl h
      have hh := (hdb t ht).mp hm
      dsimp [t] at hh
      linarith
    · intro h
      have hm := (hdb t ht).mpr (by dsimp [t]; linarith)
      rw [he] at hm
      exact frontier_top_at_interior_abscissa d.leftExit inside hm

/-- The two shadow colors use only the selected exit and the candidate's
incident supporting line. Both tests include the missing-neighbor cases. -/
theorem shadowIntervalTest {S T : Finset Point} {H : Finset Shortcut}
    (c d : PointCertificate S T H) (hcd : c.origin.1 < d.origin.1) :
    let B := clippedRegion (upperClosure T) H
    (Shadow c.rays d.rays B true ↔ rightShadowTest d.rays c.right) ∧
    (Shadow d.rays c.rays B false ↔ leftShadowTest c.rays d.left) :=
  ⟨(c.right_shadow_iff d hcd).trans (rightTest_iff c d).symm,
   (c.left_shadow_iff d hcd).trans (leftTest_iff c d).symm⟩

namespace VertexRays

theorem directions_unique {S : Finset Point} {p : Point} (r s : VertexRays S p) :
    r.toRight = s.toRight ∧ r.toLeft = s.toLeft := by
  constructor
  · have hr := r.rightEdge
    have hs := s.rightEdge
    cases h₁ : r.toRight <;> rw [h₁] at hr <;> cases h₂ : s.toRight <;> rw [h₂] at hs
    · obtain ⟨q,hq,hx,_⟩ := hs.1
      exact False.elim (hx.not_ge (hr _ hq))
    · obtain ⟨q,hq,hx,_⟩ := hr.1
      exact False.elim (hx.not_ge (hs _ hq))
    · obtain ⟨q,hq,hx,rfl⟩ := hr.1
      obtain ⟨z,hz,hy,rfl⟩ := hs.1
      exact congrArg some (((dual_le_right hx _).mp (hs.2 _ hq)).antisymm
        ((dual_le_right hy _).mp (hr.2 _ hz)))
  · have hr := r.leftEdge
    have hs := s.leftEdge
    cases h₁ : r.toLeft <;> rw [h₁] at hr <;> cases h₂ : s.toLeft <;> rw [h₂] at hs
    · obtain ⟨q,hq,hx,_⟩ := hs.1
      exact False.elim (hx.not_ge (hr _ hq))
    · obtain ⟨q,hq,hx,_⟩ := hr.1
      exact False.elim (hx.not_ge (hs _ hq))
    · obtain ⟨q,hq,hx,rfl⟩ := hr.1
      obtain ⟨z,hz,hy,rfl⟩ := hs.1
      exact congrArg some (((dual_le_left hy _).mp (hr.2 _ hz)).antisymm
        ((dual_le_left hx _).mp (hs.2 _ hq)))

theorem directions_congr {S : Finset Point} {p q : Point} (r : VertexRays S p) (s : VertexRays S q)
    (he : p = q) : r.toRight = s.toRight ∧ r.toLeft = s.toLeft := by
  subst q
  exact directions_unique r s

end VertexRays

/-- Under changes to the opposite shortcuts a retained selected exit yields
the same shadow color for every surviving interior candidate. Each direction
requires only its own selected exit. -/
theorem retainedExitsPreserveColors {S T U : Finset Point} {H K : Finset Shortcut}
    (c d : PointCertificate S T H) (c' d' : PointCertificate S U K)
    (hcd : c.origin.1 < d.origin.1) (hc : c.origin = c'.origin) (hd : d.origin = d'.origin) :
    (c.right = c'.right →
      (Shadow c.rays d.rays (clippedRegion (upperClosure T) H) true ↔
       Shadow c'.rays d'.rays (clippedRegion (upperClosure U) K) true)) ∧
    (d.left = d'.left →
      (Shadow d.rays c.rays (clippedRegion (upperClosure T) H) false ↔
       Shadow d'.rays c'.rays (clippedRegion (upperClosure U) K) false)) := by
  have hcd' := hd ▸ hc ▸ hcd
  obtain ⟨h₁,h₂⟩ := shadowIntervalTest c d hcd
  obtain ⟨h₃,h₄⟩ := shadowIntervalTest c' d' hcd'
  rw [h₁,h₂,h₃,h₄]
  constructor
  · intro he
    simp [rightShadowTest,(d.rays.directions_congr d'.rays hd).1,he,hd]
  · intro he
    simp [leftShadowTest,(c.rays.directions_congr c'.rays hc).2,he,hc]

end DCH
