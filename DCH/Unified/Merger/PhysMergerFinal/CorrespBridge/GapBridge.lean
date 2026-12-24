module
public import DCH.Unified.Merger.DisjointCoreBack.GapSpacing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open Set DCH.Merger DisjointCoreBack MarkerGap
open scoped Classical

/-- At an unmarked new column, the three ways the old spacing proof can
fail must fall in the interior of a renewed gap. -/
def GapChanges (V T : Finset Point) (K N : Finset Shortcut) (F E : Finset Point)
    (Z W : Set ℝ) {S : Finset Point} {H : Finset Shortcut} (gs : List (MarkerGap S T H)) :=
  ∀ x ∈ W, ¬ MarkedColumn E x →
    (x ∉ Z ∨ MarkedColumn F x ∨
      (∃ p : Point, p.1 = x ∧ p ∈ ClippedChain T N ∧ p ∉ ClippedChain V K)) →
    ∃ g ∈ gs, x ∈ g.slab

theorem gapFrame_of_local_window {S V T : Finset Point} {H K N : Finset Shortcut}
    {F E : Finset Point} {Z W : Set ℝ} {gs : List (MarkerGap S T H)}
    (ends : ∀ g ∈ gs, g.lo ∈ E ∧ g.hi ∈ E)
    (left : ∀ z ∈ E, ∃ l ∈ F, l.1 ≤ z.1)
    (right : ∀ z ∈ E, ∃ r ∈ F, z.1 ≤ r.1)
    (changes : GapChanges V T K N F E Z W gs) : GapFrame V T K N F E Z W gs := by
  refine ⟨ends,left,right,?_⟩
  intro x inZone unmarked outside
  have noChange : ¬ (x ∉ Z ∨ MarkedColumn F x ∨
      (∃ p : Point, p.1 = x ∧ p ∈ ClippedChain T N ∧ p ∉ ClippedChain V K)) := by
    intro change_
    obtain ⟨g,mg,inside⟩ := changes x inZone unmarked change_
    exact outside g mg inside
  refine ⟨by by_contra h; exact noChange (.inl h), fun h => noChange (.inr (.inl h)), ?_⟩
  intro p hp live
  by_contra retired
  exact noChange (.inr (.inr ⟨p,hp,live,retired⟩))

theorem gapFrame_of_bracketing_markers {S V T : Finset Point} {H K N : Finset Shortcut}
    {F E : Finset Point} {Z W : Set ℝ} {gs : List (MarkerGap S T H)} {l r : Point}
    (ends : ∀ g ∈ gs, g.lo ∈ E ∧ g.hi ∈ E)
    (left : l ∈ F) (right : r ∈ F)
    (brackets : ∀ z ∈ E, l.1 ≤ z.1 ∧ z.1 ≤ r.1)
    (changes : GapChanges V T K N F E Z W gs) : GapFrame V T K N F E Z W gs :=
  gapFrame_of_local_window ends (fun z mz => ⟨l,left,(brackets z mz).1⟩)
    (fun z mz => ⟨r,right,(brackets z mz).2⟩) changes

/-- The endpoint, bracket and change checks for one archive window. -/
structure LocalGapWindow (V T : Finset Point) (K N : Finset Shortcut) (F E : Finset Point)
    (Z W : Set ℝ) {S : Finset Point} {H : Finset Shortcut}
    (gs : List (MarkerGap S T H)) : Prop where
  ends : ∀ g ∈ gs, g.lo ∈ E ∧ g.hi ∈ E
  brackets : E.Nonempty → ∃ l ∈ F, ∃ r ∈ F, ∀ z ∈ E, l.1 ≤ z.1 ∧ z.1 ≤ r.1
  changes : GapChanges V T K N F E Z W gs

theorem LocalGapWindow.frame {V T K N F E Z W S H} {gs : List (MarkerGap S T H)}
    (window : LocalGapWindow V T K N F E Z W gs) : GapFrame V T K N F E Z W gs := by
  rcases E.eq_empty_or_nonempty with empty|nonempty
  · exact gapFrame_of_local_window window.ends
      (fun z mz => by simp [empty] at mz) (fun z mz => by simp [empty] at mz) window.changes
  obtain ⟨l,ml,r,mr,span⟩ := window.brackets nonempty
  exact gapFrame_of_bracketing_markers window.ends ml mr span window.changes

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
