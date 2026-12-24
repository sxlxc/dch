module

public import DCH.Merger.ReestablishFusedMargins
import Mathlib.Tactic

/-! A double-cut report is exactly the case of strict reverse polarity
throughout a nonempty working slab. This characterizes the branch using
only the two input roofs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SiteBand
open Set Overlay
variable {S T U : Finset Point} {G : Finset Shortcut}
local notation "B" => SiteBand S T G

theorem Fused.join_iff {l r : ℝ} {F : List B} (s : Fused U l r F) (model : RoofSite S T U G l r) (width : l<r) :
    (∃ x y, .reversed (.cut x) (.cut y)∈F) ↔ ∀ t∈Icc l r, roof (UpperChain U) t<roof (UpperChain S) t := by
  constructor
  · rintro ⟨x,y,m⟩ t within
    obtain ⟨rfl,rfl,_⟩ := s.only_join m
    have sign := (s.tiling.restrictions _ m).1
    rcases eq_or_lt_of_le within.1 with rfl|lo
    · exact sign.1
    rcases eq_or_lt_of_le within.2 with rfl|hi
    · exact sign.2.1
    · exact sign.2.2 t ⟨lo,hi⟩
  · intro below
    obtain ⟨b,m⟩ : ∃ b,b∈F := by
      cases F with
      | nil => have tile := s.tiling; cases tile; exact width.false.elim
      | cons b F => exact ⟨b,List.mem_cons_self⟩
    obtain ⟨sign,low,w,high⟩ := s.tiling.restrictions b m
    have le : b.lo∈Icc l r := ⟨low,w.le.trans high⟩
    have ge : b.hi∈Icc l r := ⟨low.trans w.le,high⟩
    have eq (e : EdgeEquality S T G) (range : e.point.1∈Icc l r) : False := (below _ range).ne ((model.frontier_height e.facing range).symm.trans e.height)
    cases b with
    | ordinary b =>
      cases b with
      | inverted e f => exact (s.ordinary _ m e f rfl).elim
      | normal p q => exact ((below _ le).not_ge (sign.2 _ ⟨le_rfl,w.le⟩)).elim
    | reversed a b =>
      cases a with
      | equality e => exact (eq e le).elim
      | cut x => cases b with | equality f => exact (eq f ge).elim | cut y => exact ⟨x,y,m⟩

end DCH.Merger.SiteBand
