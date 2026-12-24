module

public import DCH.Merger.Damage
import Mathlib.Tactic

/-! Boundary arcs in vertical-fibre order. The downward left and right sides
are represented with their opposite traversal directions. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

/-- First sort by abscissa, then up the extreme left side or down the
extreme right side. On all finite upper edges the abscissa is sufficient. -/
def arcKey (leftX : ℝ) (p : Point) : ℝ ×ₗ ℝ :=
  toLex (p.1,if p.1 = leftX then p.2 else -p.2)

private theorem arc_lt_of_x {a b : Point} (l : ℝ) (h : a.1 < b.1) : arcKey l a < arcKey l b :=
  Prod.Lex.left _ _ h

theorem arcKey_injective (l : ℝ) : Function.Injective (arcKey l) := by
  intro a b h
  have h₁ := congrArg (fun z : ℝ ×ₗ ℝ => (ofLex z).1) h
  have h₂ := congrArg (fun z : ℝ ×ₗ ℝ => (ofLex z).2) h
  change a.1 = b.1 at h₁
  change (if a.1=l then a.2 else -a.2) = (if b.1=l then b.2 else -b.2) at h₂
  rw [h₁] at h₂
  split at h₂ <;> simp_all [Prod.ext_iff]

namespace PointCertificate
variable {S T : Finset Point} {H : Finset Shortcut}

theorem hit_distinct_or_equal (c : PointCertificate S T H) :
    c.left.1 < c.right.1 ∨ c.left = c.right := by
  rcases eq_or_lt_of_le (c.origin_mem.1.trans c.origin_mem.2) with he | hlt
  · right
    have hl := le_antisymm c.origin_mem.1 (c.origin_mem.2.trans he.ge)
    have hr := he.symm.trans hl
    have eL : c.rays.toRight = none := by
      cases h : c.rays.toRight with
      | none => rfl
      | some k =>
        simp [left,VertexRays.leftPoint,h] at hl
        linarith [c.leftPos]
    have eR : c.rays.toLeft = none := by
      cases h : c.rays.toLeft with
      | none => rfl
      | some k =>
        simp [right,VertexRays.rightPoint,h] at hr
        linarith [c.rightPos]
    obtain ⟨a,_,_,_,_,hf,_,_⟩ := c.rays.exits c.inside
    have same (t : ℝ) : c.rays.leftPoint t = c.rays.rightPoint t := by
      simp [VertexRays.leftPoint,VertexRays.rightPoint,eL,eR]
    have hrc := c.rightExit
    rw [←same] at hrc
    have ht := ((hf _ c.leftPos.le).mp c.leftExit).trans ((hf _ c.rightPos.le).mp hrc).symm
    exact (congrArg c.rays.leftPoint ht).trans (same _)
  · exact Or.inl hlt

theorem arc_order (c : PointCertificate S T H) (l : ℝ) : arcKey l c.left ≤ arcKey l c.right := by
  rcases c.hit_distinct_or_equal with h | h
  · exact (arc_lt_of_x l h).le
  · rw [h]

theorem ordered_extents {Q : Finset (PointCertificate S T H)}
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval)
    {c d : PointCertificate S T H} (hc : c ∈ Q) (hd' : d ∈ Q) (hx : c.origin.1 < d.origin.1) :
    c.right.1 < d.left.1 := by
  by_contra! he
  have hn : c ≠ d := fun hh => hx.ne (congrArg (fun z => z.origin.1) hh)
  let t := max c.left.1 d.left.1
  exact Set.disjoint_left.mp (hd hc hd' hn) (show t ∈ c.interval from
    ⟨le_max_left ..,max_le (c.origin_mem.1.trans c.origin_mem.2) he⟩) (show t ∈ d.interval from
    ⟨le_max_right ..,max_le ((c.origin_mem.1.trans hx.le).trans d.origin_mem.2)
      (d.origin_mem.1.trans d.origin_mem.2)⟩)

/-- The counting argument does not depend on the magnitude of an abscissa:
any interval of the full boundary order has at most two unpaired ray hits. -/
theorem origin_count_on_arc (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval)
    (l : ℝ) (U : Set (ℝ ×ₗ ℝ)) (hu : U.OrdConnected) :
    let L := Q.filter fun c => arcKey l c.left ∈ U
    let R := Q.filter fun c => arcKey l c.right ∈ U
    2*(L ∪ R).card ≤ L.card+R.card+2 := by
  let L := Q.filter fun c => arcKey l c.left ∈ U
  let R := Q.filter fun c => arcKey l c.right ∈ U
  have oneL : (L \ R).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd'
    obtain ⟨hc,hcn⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hd',hdn⟩ := Finset.mem_sdiff.mp hd'
    obtain ⟨hc,hcl⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd',hdl⟩ := Finset.mem_filter.mp hd'
    by_contra hn
    rcases (distinct_x hd hc hd' hn).lt_or_gt with h | h
    · exact hcn (Finset.mem_filter.mpr ⟨hc,hu.out hcl hdl ⟨c.arc_order l,
        (arc_lt_of_x l (ordered_extents hd hc hd' h)).le⟩⟩)
    · exact hdn (Finset.mem_filter.mpr ⟨hd',hu.out hdl hcl ⟨d.arc_order l,
        (arc_lt_of_x l (ordered_extents hd hd' hc h)).le⟩⟩)
  have oneR : (R \ L).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd'
    obtain ⟨hc,hcn⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hd',hdn⟩ := Finset.mem_sdiff.mp hd'
    obtain ⟨hc,hcr⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd',hdr⟩ := Finset.mem_filter.mp hd'
    by_contra hn
    rcases (distinct_x hd hc hd' hn).lt_or_gt with h | h
    · exact hdn (Finset.mem_filter.mpr ⟨hd',hu.out hcr hdr
        ⟨(arc_lt_of_x l (ordered_extents hd hc hd' h)).le,d.arc_order l⟩⟩)
    · exact hcn (Finset.mem_filter.mpr ⟨hc,hu.out hdr hcr
        ⟨(arc_lt_of_x l (ordered_extents hd hd' hc h)).le,c.arc_order l⟩⟩)
  have hL := Finset.card_sdiff_add_card_inter L R
  have hR := Finset.card_sdiff_add_card_inter R L
  have hU := Finset.card_union_add_card_inter L R
  rw [Finset.inter_comm R L] at hR
  change 2*(L ∪ R).card ≤ L.card+R.card+2
  omega

end PointCertificate
end DCH
