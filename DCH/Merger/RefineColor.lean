module

public import DCH.Merger.SiteColors
public import DCH.Merger.BoundaryGap
public import DCH.Merger.Potential
import Mathlib.Tactic

/-! # Geometric outcomes of the site splitter's color search

A covered interval between selected boundaries has an ordinary tangent
witness even when its inner inputs have not been classified by polarity.
An uncovered interior pivot can be selected without intersecting either
boundary's extent, and releases the five units for subdivision.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "B" => clippedRegion (upperClosure T) H

theorem coveredSite_gap (p q : C) (ordered : p.origin.1 < q.origin.1)
    (separated : p.right.1 < q.left.1)
    (covered : ∀ c : Point, ∀ r : VertexRays S c, c.1 ∈ Icc p.origin.1 q.origin.1 →
      rightShadowTest r p.right ∨ leftShadowTest r q.left) :
    Nonempty (TangentGap p q) := by
  let red (c : Point) := ∃ r : VertexRays S c, rightShadowTest r p.right
  let blue (c : Point) := ∃ r : VertexRays S c, leftShadowTest r q.left
  have hp : red p.origin := ⟨p.rays,.inl p.origin_mem.2⟩
  have hq : ¬ red q.origin := by
    rintro ⟨r,h⟩
    have same := (r.directions_congr q.rays rfl).1
    have yes : rightShadowTest q.rays p.right := by simpa [rightShadowTest,same] using h
    exact separated.not_ge ((rightTest_iff p q).mp yes)
  have all (v : Point) (hv : v ∈ upperVertices S) (hi : v.1 ∈ Icc p.origin.1 q.origin.1) :
      red v ∨ blue v := by
    obtain ⟨ray⟩ := VertexRays.exists_at hv
    exact (covered v ray hi).imp (fun h => ⟨ray,h⟩) (fun h => ⟨ray,h⟩)
  obtain ⟨u,v,edge,hx,hy,⟨a,ar⟩,⟨b,bb⟩⟩ :=
    exists_adjacent_transition p.rays.vertex q.rays.vertex ordered red blue hp hq all
  exact tangentGap_of_above p q edge (right_exit_above_outgoing_ray p a edge hx.1 ar)
    (left_exit_above_incoming_ray b q edge hy.2 bb)

theorem uncoveredPivot_select (p q : C) {v : Point} (r : VertexRays S v)
    (inside : v ∈ interior B) (red : ¬rightShadowTest r p.right)
    (blue : ¬leftShadowTest r q.left) :
    ∃ c : C, c.origin = v ∧ p.right.1 < c.left.1 ∧ c.right.1 < q.left.1 := by
  obtain ⟨c,eq⟩ := PointCertificate.exists_at r.vertex inside
  subst v
  obtain ⟨sl,sr⟩ := r.directions_congr c.rays rfl
  have noR : ¬rightShadowTest c.rays p.right := by simpa [rightShadowTest,sl] using red
  have noB : ¬leftShadowTest c.rays q.left := by simpa [leftShadowTest,sr] using blue
  exact ⟨c,rfl,lt_of_not_ge (fun h => noR ((rightTest_iff p c).mpr h)),
    lt_of_not_ge (fun h => noB ((leftTest_iff c q).mpr h))⟩

/-- An uncovered provisional input has an exact geometric branch: select it
with both separated ray extents, or start handling its non-interior alignment.
The proper split uses the existing global credit on that one input. -/
theorem refineSplit (p q : C) {v : Point} (r : VertexRays S v)
    (red : ¬rightShadowTest r p.right) (blue : ¬leftShadowTest r q.left)
    (csp n l k : ℕ) (budget : 5 ≤ csp) (parts : l+k ≤ n)
    (u w : BoundaryRole) :
    v ∉ interior B ∨ ∃ c : C, c.origin = v ∧ p.right.1 < c.left.1 ∧ c.right.1 < q.left.1 ∧
      1 + sitePotential l u .verticalAlignment false + sitePotential k .verticalAlignment w false +
        Phase.selected.credit csp ≤ sitePotential n u w false + Phase.unselected.credit csp := by
  by_cases inside : v ∈ interior B
  · obtain ⟨c,eq,hL,hR⟩ := uncoveredPivot_select p q r inside red blue
    exact .inr ⟨c,eq,hL,hR,split_site_credit budget parts u w⟩
  · exact .inl inside

end DCH.Merger
