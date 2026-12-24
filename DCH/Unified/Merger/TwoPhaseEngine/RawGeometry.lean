module
public import DCH.Unified.Merger.TwoPhaseEngine.RawWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open DCH.Merger Overlay Set
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {lo hi : ℝ}

theorem raw_chain (T : Finset Point) : ClippedChain T ∅ = upperVertices T := by
  simp [ClippedChain,upperVertices,clippedRegion]

theorem raw_height (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (site : RoofSite S T (discretize T H) H lo hi)
    (e : EdgeEquality S T H) (range : e.point.1 ∈ Icc lo hi) :
    e.point.2 = roof (UpperChain T) e.point.1 := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  have span := (discretize_innerSpan _).mp (site.outerSpan _ range)
  have m : e.point ∈ upperClosure T := (isClosed_upperClosure T).closure_eq ▸ front.1
  exact (closure_iff_roof.mp m).2.antisymm
    (le_of_not_gt fun lt => front.2 (interior_iff_roof.mpr ⟨span,lt⟩))

theorem raw_polarity (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (site : RoofSite S T (discretize T H) H lo hi) {z : ℝ} (m : z ∈ Icc lo hi)
    (pos : roof (UpperChain (discretize T H)) z < roof (UpperChain S) z) :
    roof (UpperChain T) z < roof (UpperChain S) z := by
  let p : Point := (z,roof (UpperChain S) z)
  have on : p ∈ upperClosure S := closure_iff_roof.mpr ⟨site.innerSpan z m,le_rfl⟩
  apply lt_of_not_ge
  intro h
  obtain ⟨⟨a,ma,la⟩,b,mb,lb⟩ := (discretize_innerSpan _).mp (site.outerSpan _ m)
  have mem : p ∈ upperClosure T := closure_iff_roof.mpr ⟨⟨⟨a,ma,la.le⟩,b,mb,lb.le⟩,h⟩
  have inside := (clipped_classification cuts on).1.mpr mem
  rw [←site.clipped] at inside
  exact pos.not_ge (closure_iff_roof.mp inside).2

theorem raw_flag (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    {v : Point} (mv : v ∈ upperVertices S) (dom : InnerSpan (UpperChain T) v.1) :
    decide (Wing.height T ∅ v ≤ v.2) = decide (Wing.height T H v ≤ v.2) := by
  have inside := (clipped_classification cuts (subset_upperClosure _ (upperVertices_subset _ mv))).2
  rw [←discretize_exact,interior_iff_roof,interior_iff_roof] at inside
  have same : upperClosure (discretize T ∅) = upperClosure T := by
    simp [discretize_exact,clippedRegion]
  have raw : v ∈ interior (upperClosure (discretize T ∅)) ↔ v ∈ interior (upperClosure T) := by rw [same]
  rw [interior_iff_roof,interior_iff_roof] at raw
  simp only [discretize_innerSpan,dom,true_and] at raw inside
  simp only [Wing.height,←not_lt,raw,inside]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
