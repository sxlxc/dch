module

public import DCH.Merger.SearchSpineDeltaWalk
import Mathlib.Tactic

/-! Skip the two persistent boundary stations. The side tests already made by the repair determine which guards are strictly inside the old expanded interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine CertificateEventDelta
variable {ids : Markers} {pub : Point → EndRow} {pt : Point} {den : ℝ}


def compact (last : Bool) : List (Option ℕ) → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; return []
  | x::xs => do
    TimeM.tick 6
    let ys ← compact last xs
    if xs.isEmpty && !last then return []
    match x with
    | none => return ys
    | some i => return i::ys

theorem compact_cost (last : Bool) (xs : List (Option ℕ)) :
    (compact last xs).time=6*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [compact,TimeM.time_bind,TimeM.time_tick,ih,List.length_cons] <;>
      split <;> simp only [TimeM.time_pure] <;> omega

theorem compact_last (last : Bool) (xs : List (Option ℕ)) (q : Option ℕ) :
    (compact last (xs++[q])).ret=(xs++(if last then [q] else [])).filterMap id := by
  induction xs with
  | nil => cases q <;> cases last <;> rfl
  | cons x xs ih =>
    have nonempty : (xs++[q]).isEmpty=false := by cases xs <;> rfl
    cases x <;> simp [compact,TimeM.ret_bind,nonempty,ih]

def retired (g : Store) (ids : Markers) (start stop : Ref) (first last : Bool) :
    TimeM ℕ (List ℕ) := do
  let raw ← readInterval g ids stop 27 start
  TimeM.tick 4
  compact last (if first then raw else raw.tail)

theorem first_rows {first : Bool} (left : Margin u i)
    (reached : u=i ∨ l.1 < i.point.1) (gap : u.point.1<l.1)
    (flag : first=decide (l.1 < i.point.1)) :
    (left.sites table).records=if first then [i] else [] := by
  subst first
  cases left with
  | same => rw [ite_eq_right (by simpa only [decide_eq_true_eq] using gap.not_gt)];rfl
  | inverted e f width =>
    rcases reached with eq|inside
    · exact False.elim (width.ne (congrArg (fun q : End => q.point.1) eq))
    rw [ite_eq_left (decide_eq_true inside)]
    rfl

theorem last_rows {last : Bool} (right : Margin j w)
    (reached : w=j ∨ j.point.1<r'.1) (gap : r'.1<w.point.1)
    (flag : last=decide (j.point.1<r'.1)) :
    ([j]++(right.sites table).records)=(if last then [j] else [])++[w] := by
  subst last
  cases right with
  | same => rw [ite_eq_right (by simpa only [decide_eq_true_eq] using gap.not_gt)];rfl
  | inverted e f width =>
    rcases reached with eq|inside
    · exact False.elim (width.ne (congrArg (fun q : End => q.point.1) eq.symm))
    rw [ite_eq_left (decide_eq_true inside)]
    rfl

end Spine
end DCH.Merger.ReversePatch
