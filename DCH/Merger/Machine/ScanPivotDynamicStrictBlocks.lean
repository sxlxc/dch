module

public import DCH.Merger.ReestablishFringeInput
public import DCH.Merger.SearchRankedTrace
import Mathlib.Tactic

/-! The previous and next links of the old archive uniquely identify a reverse segment by either guard. This is an invariant of the actual lists of held cells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical

namespace Gaps
open GuardIndex
variable {S T V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {source : CandidateTable V} {dest : CandidateTable T} {lo hi : Point} {v : SpliceView}
  {a b p q : SiteEnd S V G} {hist : Sites table a b} {part : hist.Local p q}
  {old : Opposite (K:=K) source hist.bands}
  {m n : HeldSegment S K source} {result next : List (HeldSegment S K dest)}
local notation "Segment" => HeldSegment S K source

theorem ordered (s : Sites table a b) (r : Opposite (K:=K) source s.bands) :
    (∀x∈r.blocks,a.point.1≤x.a.point.1 ∧ x.a.point.1<x.b.point.1 ∧ x.b.point.1≤b.point.1) ∧
    r.blocks.Pairwise (fun x y => x.b.point.1≤y.a.point.1) := by
  induction s with
  | done => cases r; exact ⟨(fun _ mem => by cases mem),.nil⟩
  | step c tail ih =>
    have le := c.width.le
    cases c with
    | forward =>
      cases r with
      | forward _ _ more =>
        obtain ⟨loc,sort⟩ := ih more
        exact ⟨fun x mem => ⟨le.trans (loc x mem).1,(loc x mem).2⟩,sort⟩
    | reverse _ _ w =>
      cases r with
      | reverse _ _ i j first last cells more =>
        obtain ⟨loc,sort⟩ := ih more
        refine ⟨?_,List.pairwise_cons.mpr ⟨?_,sort⟩⟩
        · intro x mem
          rcases List.mem_cons.mp mem with rfl|later
          · change _≤ i.point.1 ∧ i.point.1<j.point.1 ∧ j.point.1≤_
            rw [first,last]
            exact ⟨le_rfl,w,tail.order⟩
          · exact ⟨le.trans (loc x later).1,(loc x later).2⟩
        · intro y mem
          change j.point.1≤_
          rw [last]
          exact (loc y mem).1

private theorem linked {α : Type} {R : α → α → Prop} {xs : List α}
    (s : xs.Pairwise R) {x y : α} (a : x∈xs) (b : y∈xs) : x=y ∨ R x y ∨ R y x := by
  induction xs with
  | nil => cases a
  | cons z tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp a with rfl|ha
    · rcases List.mem_cons.mp b with rfl|b
      · exact .inl rfl
      · exact .inr (.inl (head _ b))
    · rcases List.mem_cons.mp b with rfl|b
      · exact .inr (.inr (head _ ha))
      · exact ih rest ha b

theorem unique_segment (a : m∈old.blocks) (b : n∈old.blocks)
    (same : m.a.point=n.a.point ∨ m.b.point=n.b.point) : m=n := by
  obtain ⟨loc,sort⟩ := ordered hist old
  have l := (loc _ a).2.1
  have r := (loc _ b).2.1
  rcases linked sort a b with eq|ab|ba
  · exact eq
  · rcases same with start|stop
    · exact (l.not_ge (ab.trans_eq (congrArg Prod.fst start.symm))).elim
    · exact (r.not_ge ((congrArg Prod.fst stop.symm).trans_le ab)).elim
  · rcases same with start|stop
    · exact (r.not_ge (ba.trans_eq (congrArg Prod.fst start))).elim
    · exact (l.not_ge ((congrArg Prod.fst stop).trans_le ba)).elim

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
