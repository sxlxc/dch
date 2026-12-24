module

public import DCH.Merger.ReestablishPayloads
import Mathlib.Tactic

/-! Two successful searches pay for the constant work of each event. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Overlay
variable {S V T U : Finset Point} {G H : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "E" => PhaseEvent S T H

private theorem shot_nonempty (r : Probe) (xs : List Edge) (p : Point) (hit_ : (shoot r xs).point=some p) :
    0<(shoot r xs).tests := by
  cases xs with
  | nil => cases hit_
  | cons x xs => simp only [shoot];split <;> exact Nat.succ_pos _

private theorem scan_nonempty (lo hi : ℝ) (xs ys : List Edge) (p : Point)
    (found : (scanInversion lo hi xs ys).hit=some p) : 0<(scanInversion lo hi xs ys).visits := by
  cases xs with
  | nil => simp [scanInversion] at found
  | cons x xs =>
    cases ys with
    | nil => simp [scanInversion] at found
    | cons y ys =>
      rw [scanInversion]
      split
      · exact Nat.succ_pos _
      · split <;> exact Nat.succ_pos _

private theorem backward_nonempty (lo hi : ℝ) (xs ys : List Edge) (p : Point)
    (found : (scanBackward lo hi xs ys).hit=some p) : 0<(scanBackward lo hi xs ys).visits := by
  cases xs with
  | nil => simp [scanBackward] at found
  | cons x xs =>
    cases ys with
    | nil => simp [scanBackward] at found
    | cons y ys =>
      rw [scanBackward]
      split
      · exact Nat.succ_pos _
      · split <;> exact Nat.succ_pos _

private theorem event_tests (W : EdgeWindows S U) (e : E) (valid : e.Realized W) : 2≤e.work W := by
  cases e with
  | selected lo hi v c =>
    have left := shot_nonempty _ _ _ valid.2.1
    have right := shot_nonempty _ _ _ valid.2.2.1
    change 2≤_+_;omega
  | inverted lo hi v e f =>
    have left := backward_nonempty _ _ _ _ _ valid.leftScan
    have right := scan_nonempty _ _ _ _ _ valid.rightScan
    change 2≤_+_;omega

theorem measured_events (W : EdgeWindows S U) (es : List E) (seen : ∀e∈es,e.Realized W) :
    2*es.length≤(es.map (PhaseEvent.work W)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := event_tests W e (seen e List.mem_cons_self)
    have tail := ih (fun x m => seen x (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,List.map_cons,List.sum_cons];omega

end DCH.Merger.Historical
