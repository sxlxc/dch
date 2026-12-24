module

public import DCH.Merger.CreateMarkerRead
import Mathlib.Tactic

/-! Recover ordered input streams for renewal from the two certificate histories. -/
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

open MarkerRead

def Historical.Cell.nextColumn : {p q : Endpoint} → Cell tab p q → Option Point
  | _,q,.forward .. => some q.toLeft
  | _,_,.reverse .. => none

theorem Historical.Cell.row_runs (cell : Cell tab p q) :
    (row p cell.nextColumn).runs=pairs (p.own++cell.markerGaps) := by
  cases cell with
  | forward p q saved sound width =>
    change emit p.toLeft p.toRight++emit p.toRight q.toLeft=_
    rw [MarkerRead.own,between sound.1.some,Cell.markerGaps,pairs,pairs,pairs,List.map_append]
  | reverse e f width out =>
    change emit (SiteEnd.equality e).toLeft (SiteEnd.equality e).toRight ++ []=_
    rw [MarkerRead.own,Cell.markerGaps,List.append_nil,List.append_nil]

def Historical.Sites.scanRows : {p q : Endpoint} → Historical.Sites tab p q → List Row
  | _,_,.done p => [row p none]
  | p,_,.step cell tail => row p cell.nextColumn::tail.scanRows

theorem Historical.Sites.scan_size (s : Historical.Sites tab p q) :
    s.scanRows.length=s.records.length+1 := by
  induction s <;> simp_all [scanRows,records]

theorem Historical.Sites.scan_columns (s : Historical.Sites tab p q) :
    s.scanRows.flatMap Row.columns=MarkerRead.columns (p::s.records) := by
  induction s with
  | done z => rfl
  | @step a b c cell tail ih =>
    change a.toLeft::a.toRight::tail.scanRows.flatMap Row.columns=_
    rw [ih]
    rfl

theorem Historical.Sites.scan_reads (s : Historical.Sites tab p q) :
    Reads s.scanRows s.markerSet s.markerGaps := by
  constructor
  · rw [s.scan_columns]
    exact increasing s.sorted_entries
  · rw [s.scan_columns,marked]
    rfl
  · induction s with
    | done z =>
      change (emit z.toLeft z.toRight ++ []) ++ []=pairs z.own
      rw [List.append_nil,List.append_nil,MarkerRead.own]
    | @step a b c cell tail ih =>
      rw [scanRows,List.flatMap_cons,cell.row_runs,ih,markerGaps]
      simp only [pairs,List.map_append]

def HeldSites.scanRows : {p q : Endpoint} → HeldSites tab p q → List Row
  | _,_,.done p => [row p none]
  | p,_,.step (q:=b) _ tail => row p (some b.toLeft)::tail.scanRows

theorem HeldSites.scan_size (s : HeldSites tab p q) :
    s.scanRows.length=s.entries.length+1 := by
  induction s <;> simp_all [scanRows,entries]

theorem HeldSites.scan_columns (s : HeldSites tab p q) :
    s.scanRows.flatMap Row.columns=MarkerRead.columns (p::s.entries) := by
  induction s with
  | done z => rfl
  | @step a b c cell tail ih =>
    change a.toLeft::a.toRight::tail.scanRows.flatMap Row.columns=_
    rw [ih]
    rfl

theorem HeldSites.scan_reads (s : HeldSites tab p q) :
    Reads s.scanRows (endMarks s.ends) s.markerGaps := by
  constructor
  · rw [s.scan_columns]
    exact increasing s.sorted_entries
  · rw [s.scan_columns,marked]
    have names : (p::s.entries).toFinset=s.ends :=
      Finset.ext fun x => (List.mem_toFinset.trans (s.in_entries x).symm)
    rw [names]
  · induction s with
    | done z =>
      change (emit z.toLeft z.toRight ++ []) ++ []=pairs z.own
      rw [List.append_nil,List.append_nil,MarkerRead.own]
    | @step a b c cell tail ih =>
      change (emit a.toLeft a.toRight++emit a.toRight b.toLeft)++tail.scanRows.flatMap Row.runs=_
      rw [ih,MarkerRead.own,between cell.clear,markerGaps,pairs,pairs,pairs,pairs,
        List.map_append,List.map_append]

end DCH.Merger
