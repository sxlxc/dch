module

public import DCH.Merger.BoundaryGap
import Mathlib.Tactic

/-! # A conservative shortcut inside a positive-width certificate

A chord through two strict vertices has those two vertices as its actual
cutting points. If an outer vertex lies strictly between them the cut is
effective. A strict clearance test on the local slab gives the paper's
conservativeness invariant, including all points on the two end rays.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set

namespace Shortcut
variable {T : Finset Point} (h : Shortcut)

theorem extent_of_vertices (hl : h.left ∈ upperVertices T) (hr : h.right ∈ upperVertices T) :
    h.extent (upperClosure T) = Icc h.left.1 h.right.1 := by
  ext x
  constructor
  · intro hx
    change (x,h.height x) ∈ upperClosure T at hx
    constructor
    · by_contra! bad
      obtain ⟨rays⟩ := VertexRays.exists_at hl
      have ray := rays.leftEdge
      cases e : rays.toLeft with
      | none =>
        rw [e] at ray
        exact bad.not_ge (VertexRays.closure_x_ge ray hx)
      | some m =>
        rw [e] at ray
        obtain ⟨⟨v,hv,hvl,hvm⟩,hm⟩ := ray
        have strict := upperVertex_slopes hl hv (upperVertices_subset _ hr) hvl h.ordered
        rw [hvm] at strict
        have bound := dual_le_on_upperClosure hm _ hx
        unfold dual at bound
        simp only [height] at bound
        nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr strict)]
    · by_contra! bad
      obtain ⟨rays⟩ := VertexRays.exists_at hr
      have out := rays.rightEdge
      cases ho : rays.toRight with
      | none =>
        rw [ho] at out
        exact bad.not_ge (VertexRays.closure_x_le out hx)
      | some m =>
        rw [ho] at out
        obtain ⟨⟨v,hv,hrv,hvm⟩,hm⟩ := out
        have strict := upperVertex_slopes hr (upperVertices_subset _ hl) hv h.ordered hrv
        rw [hvm] at strict
        have bound := dual_le_on_upperClosure hm _ hx
        unfold dual at bound
        simp only [height] at bound
        have anch : edgeSlope h.left h.right*(h.right.1-h.left.1) = h.right.2-h.left.2 := by
          unfold edgeSlope
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.ordered.ne')
        nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr strict)]
  · intro hx
    exact below_chord_mem (upperVertices_subset _ hl) (upperVertices_subset _ hr) h.ordered hx le_rfl

theorem effective_of_between (hl : h.left ∈ T) (hr : h.right ∈ T) {p : Point}
    (hp : p ∈ upperVertices T) (hlp : h.left.1 < p.1) (hpr : p.1 < h.right.1) :
    h.effective T := by
  refine ⟨p,hp,?_⟩
  have strict := upperVertex_slopes hp hl hr hlp hpr
  unfold edgeSlope at strict
  rw [div_lt_div_iff₀ (sub_pos.mpr hpr) (sub_pos.mpr hlp)] at strict
  unfold height edgeSlope
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ (sub_pos.mpr h.ordered)]
  linarith

/-- A strict clearance check is needed only where the cutting line meets
the outer closure. Vertices of the original outer set give the exact extent. -/
theorem local_of_clear {S : Finset Point} (hl : h.left ∈ upperVertices T)
    (hr : h.right ∈ upperVertices T)
    (clear : ∀ p ∈ upperClosure S, p.1 ∈ Icc h.left.1 h.right.1 → p.2 < h.height p.1) :
    h.Local (upperClosure S) (upperClosure T) := by
  intro p hp q hq hcol hy
  have hm : (p.1,h.height p.1) ∈ upperClosure T := by
    obtain ⟨y,hy',hc⟩ := hq
    exact ⟨y,hy.trans hy',hcol ▸ hc⟩
  apply Or.inl (clear p hp ?_)
  exact (h.extent_of_vertices hl hr) ▸ (show p.1 ∈ h.extent (upperClosure T) from hm)

/-- Cutting a strict outer chain by an effective chord removes exactly the
open run of vertices between its defining endpoints. Its clipped boundary
follows that one chord across the whole edited run. -/
theorem clipped_roof (hl : h.left ∈ upperVertices T) (hr : h.right ∈ upperVertices T)
    {x : ℝ} (hx : x ∈ Icc h.left.1 h.right.1) (y : ℝ) :
    (x,y) ∈ clippedRegion (upperClosure T) {h} ↔ y ≤ h.height x := by
  constructor
  · intro hp
    exact (mem_clippedRegion.mp hp).2 h (by simp)
  · intro hy
    refine mem_clippedRegion.mpr ⟨?_,?_⟩
    · exact below_chord_mem (upperVertices_subset _ hl) (upperVertices_subset _ hr) h.ordered hx hy
    · simpa using hy

theorem cut_vertices (hl : h.left ∈ upperVertices T) (hr : h.right ∈ upperVertices T)
    {p : Point} (hp : p ∈ upperVertices T) :
    p ∉ clippedRegion (upperClosure T) {h} ↔ p.1 ∈ Ioo h.left.1 h.right.1 := by
  constructor
  · intro hn
    have above : h.height p.1 < p.2 := by
      by_contra! hy
      exact hn (mem_clippedRegion.mpr ⟨hp.1,by simpa using hy⟩)
    have hx : p.1 ∈ h.extent (upperClosure T) := by
      obtain ⟨z,hz,hc⟩ := hp.1
      exact ⟨z,above.le.trans hz,hc⟩
    rw [h.extent_of_vertices hl hr] at hx
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro eq
      have same := upperVertex_x_injective hl hp eq
      rw [←same] at above
      simp [height] at above
    · intro eq
      have same := upperVertex_x_injective hp hr eq
      rw [same] at above
      have eqR : h.height h.right.1 = h.right.2 := by
        unfold height edgeSlope
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ordered.ne')]
        ring
      exact above.ne eqR
  · intro hx hc
    have strict := upperVertex_slopes hp (upperVertices_subset _ hl) (upperVertices_subset _ hr) hx.1 hx.2
    have hy := (mem_clippedRegion.mp hc).2 h (by simp)
    unfold edgeSlope at strict
    rw [div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)] at strict
    unfold height edgeSlope at hy
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr h.ordered)] at hy
    linarith

/-- Instantiate the shortcut in the interior of a point certificate. The
new line preserves the inner hull's membership and interior tests. -/
theorem in_point_certificate {S : Finset Point} {H : Finset Shortcut} (c : PointCertificate S T H)
    (hl : h.left ∈ upperVertices T) (hr : h.right ∈ upperVertices T)
    (leftOuter : h.left ∈ frontier (clippedRegion (upperClosure T) H))
    (rightOuter : h.right ∈ frontier (clippedRegion (upperClosure T) H))
    (hleft : c.left.1 < h.left.1) (hright : h.right.1 < c.right.1) :
    h.Local (upperClosure S) (upperClosure T) :=
  h.local_of_clear hl hr (fun _ hp hx => cut_in_point_certificate c h leftOuter rightOuter hleft hright hp hx)

end Shortcut

end DCH
