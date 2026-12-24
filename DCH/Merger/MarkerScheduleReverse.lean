module

public import DCH.Merger.MarkerScheduleHeld
public import DCH.Merger.HeldSegments
import Mathlib.Tactic

/-! Splice the reverse streaks across ordinary forward bands. A skipped interval has no point in the strict reverse polarity. -/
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

variable {K : Finset Shortcut} {rev : CandidateTable T}
  {bs : List (SiteBand S T H)}

theorem Historical.Sites.reverse_schedule (s : Sites tab p q) (rv : Opposite (K:=K) rev s.bands) :
    MarkerSchedule (reverseZone S T H) p.point.1 q.point.1 (endMarks rv.ends) rv.markerGaps := by
  induction s with
  | done z =>
    cases rv
    exact MarkerSchedule.skip le_rfl (fun _ x => (lt_irrefl _ (x.1.trans x.2)).elim)
      (by simp [Opposite.ends,endMarks])
  | @step a b c cell tail ih =>
    cases cell with
    | forward p q archive sound width =>
      cases rv with
      | forward _ _ more =>
        have empty (x) (h : x∈Icc a.point.1 b.point.1) : x∉reverseZone S T H :=
          (sound.2 x h).not_gt
        have left := MarkerSchedule.skip (S:=T) (T:=S) (H:=K) (E:=∅) width.le
          (fun x h => empty _ (Ioo_subset_Icc_self h)) (by simp)
        simpa only [Finset.empty_union,List.nil_append,Opposite.ends,Opposite.markerGaps] using
          left.append (ih more) (fun m => (empty _ ⟨width.le,le_rfl⟩ m).elim)
    | reverse e f width out =>
      cases rv with
      | reverse _ _ l r low high cells more =>
        have front := cells.schedule (Z:=reverseZone S T H)
        simp only [SiteEnd.toLeft,SiteEnd.toRight,low,high] at front
        have endpoint : r.point∈endMarks cells.ends :=
          Finset.mem_biUnion.mpr ⟨_,cells.last_end,(SiteEnd.exit_mem _).2⟩
        change MarkerSchedule _ e.point.1 c.point.1
          (endMarks (insert (.equality l) (insert (.equality r) (cells.ends∪more.ends))))
          (cells.markerGaps++more.markerGaps)
        rw [cells.full_names,endMarks_union]
        exact front.append (ih more)
          (fun _ => ⟨_,Finset.mem_union_left _ endpoint,congrArg Prod.fst high⟩)

theorem Opposite.schedule_size (rv : Opposite (K:=K) rev bs) :
    rv.markerGaps.length≤(rv.blocks.map (fun piece => 2*piece.cells.entries.length+1)).sum := by
  induction rv with
  | done => rfl
  | forward _ _ tail ih => exact ih
  | reverse _ _ _ _ _ _ cells tail ih =>
    simp only [markerGaps,blocks,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add cells.schedule_size ih

end DCH.Merger
