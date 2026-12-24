module

public import DCH.Merger.JoinedStreak
import Mathlib.Tactic

/-! Initialize a lost-equality boundary with the actual ordinate returned
by the vertical lookup. A shrinking facing region cannot move an old
boundary point into its interior. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U V : Finset Point} {H K : Finset Shortcut}

def InitialEnd.equalityHandle : InitialEnd S T U H → Option (EdgeEquality S T H)
  | .fixed (.equality e) => some e
  | _ => none

theorem classifyOldEquality {lo hi : ℝ} (e : EdgeEquality S V K) (s : ColumnArray (UpperChain U))
    (model : RoofSite S T U H lo hi) (range : e.point.1 ∈ Icc lo hi) (valid : s.Valid e.point.1)
    (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ endpoint : InitialEnd S T U H, endpoint.point = e.point ∧
      (if (s.vertical e.point.1).2 < e.point.2 then
        endpoint.inversions = 1 else ∃ a, endpoint.equalityHandle=some a ∧ a.point=e.point) := by
  have on := s.vertical_on (upperChain_increasing U) valid (model.span range)
  have height := ((graph_roof (upperChain_increasing U) _).mp on).2
  rw [s.vertical_x] at height
  by_cases lower : (s.vertical e.point.1).2 < e.point.2
  · exact ⟨.inverted e.point e.height (height ▸ lower),rfl,by simp [lower,InitialEnd.inversions]⟩
  have under : e.point.2 ≤ roof (UpperChain U) e.point.1 := (le_of_not_gt lower).trans_eq height
  have eq : e.point.2 = roof (UpperChain U) e.point.1 := under.antisymm (le_of_not_gt (fun lt => by
    have inside := (interior_iff_roof (S := U) (p := e.point)).mpr ⟨model.outerSpan _ range,lt⟩
    rw [model.clipped] at inside
    exact e.facing.2 (interior_mono shrunk inside)))
  obtain ⟨a,same⟩ := model.equality_record ⟨range,e.height,eq⟩
  exact ⟨.fixed (.equality a),same,by simp [lower,InitialEnd.equalityHandle,same]⟩

end DCH.Merger
