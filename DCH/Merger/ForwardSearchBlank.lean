module

public import DCH.Merger.ForwardSearchSlots
public import DCH.Merger.BlankForward
import Mathlib.Tactic

/-! An empty repair interval keeps the entire forward thread, including every suspended numeric search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace.Blank
variable {l r : Point} {v : SpliceView} {V : Finset Point} {old : List CutGuard}
  {p q : SiteEnd S V H} {tab : CandidateTable S}
variable (edit : Blank v V T H old l r)

theorem save (c : Cell tab p q) (t : List SearchSlot) :
    (edit.cell c).save t=c.save t := by
  cases c with
  | forward => cases p <;> cases q <;> rfl
  | reverse => rfl

theorem slots (s : Sites tab p q) : (edit.sites s).slots=s.slots := by
  induction s with
  | done => rfl
  | step c tail ih => simp only [sites,Sites.slots,edit.save,ih]

end SourceFace.Blank
end DCH.Merger
