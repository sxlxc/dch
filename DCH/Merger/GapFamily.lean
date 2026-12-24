module

public import DCH.Merger.GapCut
import Mathlib.Tactic

/-! # Independent shortcuts from horizontally disjoint certified gaps

For each marker gap that hides at least one strict input, CreateSC chooses
the first and last eligible original input. The cuts can be applied together.
The remaining original vertices in the gap are precisely those two endpoints.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

structure GapCut (S T : Finset Point) (H : Finset Shortcut) where
  lo : Point
  hi : Point
  witness : SlabWitness S T H lo hi
  cut : Shortcut
  leftVertex : cut.left ∈ upperVertices T
  rightVertex : cut.right ∈ upperVertices T
  start : lo.1 < cut.left.1
  finish : cut.right.1 < hi.1
  intervening : ∃ p ∈ upperVertices T, p.1 ∈ Ioo cut.left.1 cut.right.1
  extremes : ∀ p ∈ upperVertices T, p.1 ∈ Ioo lo.1 hi.1 →
    p.1 ∈ Icc cut.left.1 cut.right.1

namespace GapCut
variable {S T : Finset Point} {H : Finset Shortcut}

def slab (g : GapCut S T H) : Set ℝ := Ioo g.lo.1 g.hi.1

theorem cut_effective (g : GapCut S T H) : g.cut.effective T := by
  obtain ⟨p,hp,hl,hr⟩ := g.intervening
  exact g.cut.effective_of_between (upperVertices_subset _ g.leftVertex)
    (upperVertices_subset _ g.rightVertex) hp hl hr

theorem cut_inside (g : GapCut S T H) : g.cut.extent (upperClosure T) ⊆ g.slab := by
  rw [g.cut.extent_of_vertices g.leftVertex g.rightVertex]
  exact fun _ h => ⟨g.start.trans_le h.1,h.2.trans_lt g.finish⟩

theorem cuts_disjoint (G : Finset (GapCut S T H)) (hG : (G : Set (GapCut S T H)).PairwiseDisjoint slab) :
    (↑(G.image cut) : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) := by
  intro a ha b hb ne
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact (hG hg hj (fun eq => ne (congrArg cut eq))).mono g.cut_inside j.cut_inside

theorem cuts_local (G : Finset (GapCut S T H)) :
    ∀ k ∈ G.image cut, k.Local (upperClosure S) (upperClosure T) := by
  intro k hk
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hk
  exact g.cut.in_certified_slab g.witness g.leftVertex g.rightVertex g.start g.finish

/-- Extremes of the eligible outer inputs survive all cuts in the family.
Every other original vertex in the same open marker gap is hidden. -/
theorem retained_iff_end (G : Finset (GapCut S T H)) (hG : (G : Set (GapCut S T H)).PairwiseDisjoint slab)
    (g : GapCut S T H) (hg : g ∈ G) {p : Point} (hp : p ∈ upperVertices T) (hsl : p.1 ∈ g.slab) :
    p ∈ clippedRegion (upperClosure T) (G.image cut) ↔ p = g.cut.left ∨ p = g.cut.right := by
  have dom := g.extremes p hp hsl
  constructor
  · intro kept
    have hk := (mem_clippedRegion.mp kept).2 g.cut (Finset.mem_image_of_mem cut hg)
    have incl : p ∈ clippedRegion (upperClosure T) {g.cut} :=
      mem_clippedRegion.mpr ⟨hp.1,by simpa using hk⟩
    have no : p.1 ∉ Ioo g.cut.left.1 g.cut.right.1 := fun h =>
      (g.cut.cut_vertices g.leftVertex g.rightVertex hp).mpr h incl
    by_cases he : p.1 = g.cut.left.1
    · exact .inl (upperVertex_x_injective hp g.leftVertex he)
    · refine .inr (upperVertex_x_injective hp g.rightVertex (dom.2.antisymm ?_))
      exact le_of_not_gt (fun h => no ⟨lt_of_le_of_ne dom.1 (Ne.symm he),h⟩)
  · intro endpoint
    refine mem_clippedRegion.mpr ⟨hp.1,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    by_contra! higher
    have active : p.1 ∈ j.cut.extent (upperClosure T) := by
      obtain ⟨y,hy,hc⟩ := hp.1
      exact ⟨y,higher.le.trans hy,hc⟩
    by_cases same : g = j
    · subst j
      have removed : p ∉ clippedRegion (upperClosure T) {g.cut} := fun h =>
        higher.not_ge ((mem_clippedRegion.mp h).2 _ (by simp))
      have inside := (g.cut.cut_vertices g.leftVertex g.rightVertex hp).mp removed
      rcases endpoint with rfl | rfl
      · exact (lt_irrefl _ inside.1)
      · exact (lt_irrefl _ inside.2)
    · exact Set.disjoint_left.mp (hG hg hj same) hsl (j.cut_inside active)

theorem preserve_classification (G : Finset (GapCut S T H)) {p : Point} (hp : p ∈ upperClosure S) :
    (p ∈ clippedRegion (upperClosure T) (G.image cut) ↔ p ∈ upperClosure T) ∧
    (p ∈ interior (clippedRegion (upperClosure T) (G.image cut)) ↔ p ∈ interior (upperClosure T)) :=
  clipped_classification (cuts_local G) hp

end GapCut
end DCH
