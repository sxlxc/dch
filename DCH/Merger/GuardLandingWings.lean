module

public import DCH.Merger.CreateForwardSpacing
public import DCH.Merger.SpliceExtremeLocality
public import DCH.Merger.GuardLandingSplit
import Mathlib.Tactic

/-! The expansion margins that were skipped by the forward walk remain strictly inverted after the edit. Active clipped contacts outside the walk keep their old pins. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

variable {z e : SiteEnd S V H} {x : ℝ}

variable {after_ : Sites tab p q} {n : ℕ} {patch : ArchivePatch part after_ n} {N : Finset Shortcut}

theorem Margin.off_zone (m : Margin i j) (zone : x∈forwardZone S V H) :
    x∉Ioo i.point.1 j.point.1 := by
  cases m with
  | same => exact fun h => h.1.asymm h.2
  | inverted _ _ _ neg => exact fun h => (neg x h).not_ge zone

theorem FringeInput.front_zone {u : Point} (h : FringeInput part prior v l r' T)
    (earlier : u∈ClippedChain T H) (now : u∈ClippedChain T N) (zone : u.1∈forwardZone S T N) :
    u.1∈forwardZone S V H := by
  have before : u∈upperVertices (discretize T H) := by rw [upperVertices,discretize_exact];exact earlier
  have updated : u∈upperVertices (discretize T N) := by rw [upperVertices,discretize_exact];exact now
  apply h.old_zone (closure_iff_roof.mp before.1).1
  change roof (UpperChain S) u.1≤roof (UpperChain (discretize T H)) u.1
  rw [←RoofSite.vertex_height before,RoofSite.vertex_height updated]
  exact zone

theorem FringeInput.pin_frame (h : FringeInput part prior v l r' T) (br : patch.Brackets l r')
    {u : Point} (earlier : u∈ClippedChain T H) (now : u∈ClippedChain T N)
    (zone : u.1∈forwardZone S T N) (out : u.1∉Icc i.point.1 j.point.1) :
    u∈ClippedChain V H ∧ u.1∈forwardZone S V H ∧
      (u.1≤patch.old.low.point.1 ∨ patch.old.high.point.1≤u.1) := by
  have prev := h.front_zone earlier now zone
  have off : u.1≤patch.old.low.point.1 ∨ patch.old.high.point.1≤u.1 := by
    rcases lt_or_ge u.1 i.point.1 with low|low
    · exact .inl (le_of_not_gt fun lt => patch.old.left.off_zone prev ⟨lt,low⟩)
    · exact .inr (le_of_not_gt fun lt => patch.old.right.off_zone prev
        ⟨lt_of_not_ge (fun le => out ⟨low,le⟩),lt⟩)
  refine ⟨(h.edit.outside_vertex H ?_).mpr earlier,prev,off⟩
  rcases off with left|right
  · exact .inl ⟨l,h.left,left.trans_lt (patch.lowColumn.symm.trans_lt br.1)⟩
  · exact .inr ⟨r',h.right,(br.2.trans_eq patch.highColumn).trans_le right⟩

end Historical

end DCH.Merger
