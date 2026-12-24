module

public import DCH.Merger.ForwardSearchSlots
public import DCH.Merger.CreateRetainCells
import Mathlib.Tactic

/-! The forward thread survives shortcut renewal cell for cell, with no search or copy. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace Historical.Preserves
variable {N : Finset Shortcut} (keep : Preserves S T H N E)
  {p q : SiteEnd S T H} {tab : CandidateTable S}

theorem save (mp : p.marks⊆E) (mq : q.marks⊆E) (c : Cell tab p q) (t : List SearchSlot) :
    (keep.cell mp mq c).save t=c.save t := by
  cases c with
  | forward => cases p <;> cases q <;> rfl
  | reverse => rfl

theorem slots (s : Sites tab p q) (h : s.markerSet⊆E) :
    (keep.sites s h).slots=s.slots := by
  induction s with
  | done => rfl
  | step c tail ih => simp only [sites,Sites.slots,keep.save,ih]

end Historical.Preserves
end DCH.Merger
