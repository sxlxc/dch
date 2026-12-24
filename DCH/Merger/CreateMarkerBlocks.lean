module

public import DCH.Merger.CreateMarkerArchives
import Mathlib.Tactic

/-! The second pass stores reverse streaks between pairs of equalities. They can be read consecutively while skipping all forward streaks. -/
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
variable {K : Finset Shortcut} {rev : CandidateTable T} {bs : List (SiteBand S T H)}

def HeldSegment.scanRows (bs : List (HeldSegment S K rev)) :=
  bs.flatMap fun b => b.cells.scanRows

theorem HeldSegment.scan_size (vs : List (HeldSegment S K rev)) :
    (scanRows vs).length=(vs.map (fun piece => piece.cells.entries.length+1)).sum := by
  induction vs <;> simp_all [scanRows,HeldSites.scan_size]

theorem Historical.Sites.reverse_reads (s : Sites tab p q) (rv : Opposite (K:=K) rev s.bands) :
    Reads (HeldSegment.scanRows rv.blocks) (endMarks rv.ends) rv.markerGaps := by
  induction s with
  | done z =>
    cases rv
    exact ⟨List.Pairwise.nil,by simp [Opposite.blocks,HeldSegment.scanRows,Opposite.ends,endMarks],rfl⟩
  | @step a b c cell tail ih =>
    cases cell with
    | forward p q archive sound width =>
      cases rv with
      | forward _ _ more => exact ih more
    | reverse e f width out =>
      cases rv with
      | reverse _ _ l r low high cells more =>
        change Reads (cells.scanRows++HeldSegment.scanRows more.blocks)
          (endMarks (insert (.equality l) (insert (.equality r) (cells.ends∪more.ends))))
          (cells.markerGaps++more.markerGaps)
        rw [cells.full_names,endMarks_union]
        refine cells.scan_reads.append (ih more) ?_
        intro x hx y hy
        have left := ((cells.schedule (Z:=∅)).bounded x hx).2
        have right := ((tail.reverse_schedule more).bounded y hy).1
        exact left.trans ((congrArg Prod.fst high).le.trans right)

theorem MarkerRead.Reads.count_runs {us : List Row} (read : Reads us E gs) :
    gs.length≤2*us.length := by
  have small (u : Row) : u.runs.length≤2 := by
    have size (x y) : (emit x y).length≤1 := by unfold emit; split <;> simp
    rw [Row.runs,List.length_append]
    refine (Nat.add_le_add (size ..) ?_ : _≤1+1)
    cases u.next with
    | none => simp
    | some => exact size ..
  have total (ws : List Row) : (ws.flatMap Row.runs).length≤2*ws.length := by
    induction ws with
    | nil => simp
    | cons u us ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := small u
      omega
  simpa only [read.runs,pairs,List.length_map] using total us

end DCH.Merger
