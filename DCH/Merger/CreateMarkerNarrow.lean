module

public import DCH.Merger.CreateMarkerCrop
import Mathlib.Tactic

/-! Pay for narrowing the site stream at the two guard faces and transport it across the removal of ineffective shortcuts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace MarkerRead

variable {us : List Row} {K : Finset Shortcut}

def narrow (a b : ℝ) : List Row → TimeM ℕ (List Row)
  | [] => do
    TimeM.tick 1
    pure []
  | u::us => do
    TimeM.tick 16
    let tail ← narrow a b us
    pure (crop a b u++tail)

theorem narrow_run (a b : ℝ) (us : List Row) :
    (narrow a b us).ret=us.flatMap (crop a b) ∧ (narrow a b us).time=16*us.length+1 := by
  induction us with
  | nil => simp [narrow]
  | cons u us ih => simp [narrow,ih];omega

theorem cropped_names (a b : ℝ) (us : List Row) (x : Point) :
    x∈(us.flatMap (crop a b)).flatMap Row.columns ↔ x∈us.flatMap Row.columns ∧ x.1∈Icc a b := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons,List.flatMap_append,List.mem_append,crop_mem,ih,
      List.flatMap_cons,List.mem_append]
    tauto

theorem cropped_pairs (a b : ℝ) (us : List Row) :
    (us.flatMap (crop a b)).flatMap Row.runs=(us.flatMap Row.runs).filter (keepPair a b) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons,List.flatMap_append,crop_runs,ih,
      List.flatMap_cons,List.filter_append]

theorem Reads.narrowed (h : Reads us E gs) (a b : ℝ) :
    Reads (narrow a b us).ret (MarkerSchedule.trimMarks a b E) (MarkerSchedule.trimGaps a b gs) := by
  rw [(narrow_run ..).1]
  refine ⟨crop_inc _ _ h.sorted,?_,?_⟩
  · ext x
    rw [List.mem_toFinset,cropped_names,MarkerSchedule.trimMarks,Finset.mem_filter,←h.names,List.mem_toFinset]
  · rw [cropped_pairs,h.runs,pairs,pairs,List.filter_map]
    rfl

theorem Reads.recast (h : Reads us E gs)
    (eq : clippedRegion (upperClosure T) K=clippedRegion (upperClosure T) H) :
    Reads us E (gs.map (MarkerSchedule.recast eq)) :=
  ⟨h.sorted,h.names,h.runs.trans (MarkerSchedule.same_columns eq).symm⟩

end MarkerRead

end DCH.Merger
