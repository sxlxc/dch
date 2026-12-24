module

public import DCH.Unified.Merger.GuardWindowBridge.Prefix
public import DCH.Unified.Merger.SiteWorklist.Banks
public import DCH.Unified.Merger.SmallSideMerger.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

/-- The creator, the bridge dispatcher and the two-phase worklist each fit in this bank. -/
abbrev extension := GuardWindowBridge.Prefix.Width + (SiteWorklist.Regs + 2)
abbrev R_pos := MergerReplaceCycle.total + extension
theorem hR_pos : 10 ≤ R_pos := MergerReplaceCycle.enough.trans (Nat.le_add_right ..)

theorem bridge_width : regs + GuardWindowBridge.Prefix.Width ≤ R_pos := by
  exact Nat.add_le_add (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem worklist_width : SiteWorklist.Regs + 2 ≤ R_pos :=
  (Nat.le_add_left ..).trans (Nat.le_add_left ..)

def PosWidth (I : Inputs) := 2 ≤ I.left.length ∧ 2 ≤ I.right.length

theorem width_iff (I : Inputs) : PosWidth I ↔ ¬ SmallSideMerger.SmallSide I := by
  unfold PosWidth SmallSideMerger.SmallSide
  omega

theorem shrink_shape {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    (w : PosWidth I) (e : LegalReplace I side p L)
    (s : SmallSideMerger.SmallSide (I.replace side p L)) :
    L = [] ∧ (I.side side).length = 2 ∧ ((I.replace side p L).side side).length = 1 := by
  have size := SmallSideMerger.size_after e
  suffices L.length = 0 ∧ (I.side side).length = 2 ∧
      ((I.replace side p L).side side).length = 1 from ⟨List.length_eq_zero_iff.mp this.1,this.2⟩
  unfold PosWidth at w
  cases side <;> simp only [SmallSideMerger.SmallSide,Inputs.replace,Inputs.side,Inputs.write,
    Bool.false_eq_true,↓reduceIte] at s size ⊢ <;>
    omega

end DCH.Unified.Merger.PosState
