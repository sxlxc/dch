module

public import DCH.Merger.MarkerScheduleBounds
import Mathlib.Tactic

/-! Choose the paid forward marker window from the exact old guard choices and the actual published archive patch. -/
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

variable {after_ : Sites tab p q} {n : ℕ}

theorem FringeInput.guard_span (h : FringeInput part prior v l r' T) :
    v.old.1∈Ioo i.toRight.1 j.toLeft.1 :=
  ⟨h.first.first_column (h.edit.old_left_link h.left).2.2.1,
   h.last.last_column (h.edit.old_right_link h.right).2.2.1⟩

theorem FringeInput.guard_columns (h : FringeInput part prior v l r' T) :
    openColumns (UpperChain (discretize T H)) i.toRight.1 j.toLeft.1≤6*v.fresh.length+50 := by
  have bound := (Sites.choice_size part h.edit h.left h.right h.first h.last
    (Finset.union_comm S V ▸ h.oldGP) h.oldDis.symm h.cuts h.shrink h.owners h.owned h.separate h.apart h.spaced).2
  apply le_trans _ bound
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  exact fun _ _ pos => Ioo_subset_Ioo (owner_before false i) (neg_le_neg_iff.mp (owner_before true j)) pos

theorem FringeInput.trim (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n) :
    MarkerSchedule.Trim patch.low.toLeft.1 patch.high.toRight.1 i.toRight.1 j.toLeft.1
      patch.window.live.markerGaps := by
  have center := h.guard_span
  have low : patch.low.point.1≤ i.toRight.1 := patch.lowColumn.trans_le
    ((patch.old.left.sites tab).order.trans (owner_before false i))
  have high : j.toLeft.1≤patch.high.point.1 :=
    ((neg_le_neg_iff.mp (owner_before true j)).trans (patch.old.right.sites tab).order).trans_eq patch.highColumn.symm
  have across := center.1.trans center.2
  exact ⟨(neg_le_neg_iff.mp (owner_before true patch.low)).trans low,across.le,
    high.trans (owner_before false patch.high),
    patch.old.left.left_trim patch.window.live h.first h.edit h.left h.shrink h.oldGP h.oldDis
      patch.lowColumn patch.lowOwner (across.trans_le high),
    patch.old.right.right_trim patch.window.live h.last h.edit h.right h.shrink h.oldGP h.oldDis
      patch.highColumn patch.highOwner (low.trans_lt across)⟩

theorem FringeInput.forward_plan (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n) :
    MarkerSchedule (forwardZone S T H) i.toRight.1 j.toLeft.1
      (MarkerSchedule.trimMarks i.toRight.1 j.toLeft.1 patch.window.live.markerSet)
      (MarkerSchedule.trimGaps i.toRight.1 j.toLeft.1 patch.window.live.markerGaps) :=
  (h.trim patch).schedule patch.window.live.schedule

end Historical

end DCH.Merger
