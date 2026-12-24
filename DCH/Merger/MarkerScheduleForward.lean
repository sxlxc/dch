module

public import DCH.Merger.MarkerScheduleSite
public import DCH.Merger.HistoricalExterior
import Mathlib.Tactic

/-! Read a marker schedule from the forward history. A reversed band contributes only its bounding equalities. -/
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

theorem MarkerSchedule.emit_length (g : Gap) : (emit g).length≤1 := by
  unfold emit
  split <;> simp

theorem SiteEnd.own_length (p : Endpoint) : p.own.length≤1 := by
  cases p with
  | selected => exact MarkerSchedule.emit_length _
  | equality => simp [own]

def Historical.Cell.markerGaps : {p q : Endpoint} → Historical.Cell tab p q → List Gap
  | _,_,.forward p q _ sound _ => p.between q sound.1.some
  | _,_,.reverse .. => []

def Historical.Sites.markerGaps : {p q : Endpoint} → Sites tab p q → List Gap
  | _,_,.done p => p.own
  | p,_,.step cell more => p.own++cell.markerGaps++more.markerGaps

def Historical.Sites.markerSet (s : Sites tab p q) : Finset Point := endMarks (p::s.records).toFinset

theorem Historical.Sites.marker_fields (s : Sites tab p q) :
    s.markerSet=fields s.certs s.equalities := by
  have eq : ends s.certs s.equalities=(p::s.records).toFinset :=
    Finset.ext fun z => (s.index z).trans List.mem_toFinset.symm
  rw [←endMarks_fields,eq,markerSet]

theorem Historical.Sites.first_mark (s : Sites tab p q) : p.toLeft∈s.markerSet :=
  Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr List.mem_cons_self,p.exit_mem.1⟩

theorem Historical.Sites.schedule (s : Sites tab p q) :
    MarkerSchedule (forwardZone S T H) p.toLeft.1 q.toRight.1 s.markerSet s.markerGaps := by
  induction s with
  | done z =>
    simpa [markerSet,endMarks,records,markerGaps] using (z.own_schedule (Z:=forwardZone S T H))
  | @step a b c cell tail ih =>
    have joined : (Sites.step cell tail).markerSet=a.marks∪tail.markerSet := by
      simp [markerSet,endMarks,records,Finset.biUnion_insert]
    rw [joined,markerGaps]
    cases cell with
    | forward p q archive sound width =>
      exact ih.prepend tail.first_mark archive.valid.2.1 sound.1.some
    | reverse e f width out =>
      rw [Cell.markerGaps,List.append_nil]
      exact ih.jump tail.first_mark width.le (fun x h => (out x h).not_ge)

theorem Historical.Sites.schedule_size (s : Sites tab p q) :
    s.markerGaps.length≤2*s.records.length+1 := by
  induction s with
  | done z => exact z.own_length
  | @step a b c cell tail ih =>
    have small : cell.markerGaps.length≤1 := by
      cases cell with
      | forward => exact MarkerSchedule.emit_length _
      | reverse => simp [Cell.markerGaps]
    simp only [markerGaps,records,List.length_append,List.length_cons]
    have := a.own_length
    omega

end DCH.Merger
