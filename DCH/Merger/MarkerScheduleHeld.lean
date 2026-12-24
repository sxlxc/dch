module

public import DCH.Merger.MarkerScheduleForward
public import DCH.Merger.ReestablishStreakLog
public import DCH.Merger.ReestablishArchiveSeparation
public import DCH.Merger.ReestablishWingPieces
import Mathlib.Tactic

/-! A reverse streak emits one gap per stored cell plus one for each selection. A suspended join emits its existing tangent gap without splitting the joined tree. -/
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

def HeldSites.markerGaps : {p q : Endpoint} → HeldSites tab p q → List Gap
  | _,_,.done p => p.own
  | p,_,.step (q:=u) cell tail => p.own++p.between u cell.clear++tail.markerGaps

theorem HeldSites.schedule (s : HeldSites tab p q) :
    MarkerSchedule Z p.toLeft.1 q.toRight.1 (endMarks s.ends) s.markerGaps := by
  induction s with
  | done z =>
    simpa [ends,endMarks,markerGaps] using (z.own_schedule (Z:=Z))
  | @step a b c cell tail ih =>
    have first : b.toLeft∈endMarks tail.ends :=
      Finset.mem_biUnion.mpr ⟨b,tail.first_end,b.exit_mem.1⟩
    have joined : endMarks (insert a tail.ends)=a.marks∪endMarks tail.ends :=
      Finset.biUnion_insert ..
    rw [ends,joined,markerGaps]
    exact ih.prepend first cell.order cell.clear

theorem HeldSites.schedule_size (s : HeldSites tab p q) :
    s.markerGaps.length≤2*s.entries.length+1 := by
  induction s with
  | done z => exact z.own_length
  | @step a b c cell tail ih =>
    have small : (a.between b cell.clear).length≤1 := MarkerSchedule.emit_length _
    simp only [markerGaps,entries,List.length_append,List.length_cons]
    have := a.own_length
    omega

variable {G K : Finset Shortcut} {rev : CandidateTable T}
  {bs : List (SiteBand S T G)}

def Opposite.markerGaps : {bs : List (SiteBand S T G)} → Opposite (K:=K) rev bs → List (MarkerGap T S K)
  | _,.done => []
  | _,.forward _ _ tail => tail.markerGaps
  | _,.reverse _ _ _ _ _ _ cells tail => cells.markerGaps++tail.markerGaps

theorem Opposite.marker_fields (rv : Opposite (K:=K) rev bs) :
    endMarks rv.ends=fields rv.selections rv.crossings := by
  rw [rv.record_index,endMarks_fields]

theorem HeldSites.full_names {l r : EdgeEquality S T H}
    (cells : HeldSites tab (.equality l) (.equality r)) (more : Finset Endpoint) :
    insert (.equality l) (insert (.equality r) (cells.ends∪more))=cells.ends∪more :=
  (Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ cells.first_end))).trans
    (Finset.insert_eq_of_mem (Finset.mem_union_left _ cells.last_end))

end DCH.Merger
