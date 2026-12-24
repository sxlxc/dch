module

public import DCH.Merger.SearchSpineLimit
public import DCH.Merger.Machine.LostEqualityProjection
import Mathlib.Tactic

/-! Decide a lost-equality incidence from its own facing edge and a
single adjacent station in the shared list. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

open Physical.PaperReplace.EqualityIndex LostEquality
variable {face other : EndRow}

/-- The caller supplies the guard of the crossing on the edge.
No pointer to the opposite end of the streak is needed. -/
def localDestination (g : Store) (right : Bool) (at_ : Ref) (face : EndRow) :
    TimeM ℕ (Option Physical.Cell) := do
  let limit ← edgeLimit g right at_
  TimeM.tick 12
  let some z := face.inside right | return none
  match limit with
  | none => return face.outside right
  | some y => return if accepted right z.point.1 y then face.outside right else none

theorem local_cost (g : Store) (right : Bool) (at_ : Ref) (face : EndRow) :
    (localDestination g right at_ face).time=21 := by
  simp only [localDestination,TimeM.time_bind,TimeM.time_tick,edgeLimit_time]
  split <;> first | rfl | split <;> rfl

theorem local_exact {right : Bool} {ptr : Ref} (col : other.column=f.point.1)
    (face_at : Facing e face.pair)
    (lim : Limit T (if right then e.point.1 else f.point.1) (if right then f.point.1 else e.point.1)
      f.point.1 (edgeLimit g right ptr).ret) :
    (localDestination g right ptr face).ret=destination right face other := by
  rcases lim with eq|⟨eq,o,vertex,pos⟩
  · simp only [localDestination,TimeM.ret_bind,eq,destination,col]
    cases face.inside right <;> rfl
  unfold Facing at face_at
  cases h : face.edge with
  | none =>
    simp [localDestination,TimeM.ret_bind,EndRow.inside,destination,h]
  | some lr =>
    obtain ⟨l,r⟩ := lr
    simp only [EndRow.pair,h,Option.map_some] at face_at
    have inside_ : accepted right (if right then r.point.1 else l.point.1) f.point.1 := by
      cases right with
      | true =>
        exact (face_at.1.2.2.2 o vertex (face_at.2.1.trans pos.1)).trans_lt pos.2
      | false =>
        have edge : o.1≤l.point.1 := le_of_not_gt (fun lt =>
          (pos.2.trans face_at.2.2).not_ge (face_at.1.2.2.2 o vertex lt))
        exact pos.1.trans_le edge
    simp only [localDestination,TimeM.ret_bind,eq,destination,col,EndRow.inside,h,Option.map_some]
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at inside_ <;> simp [inside_]

end Spine
end DCH.Merger.ReversePatch
