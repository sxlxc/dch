module

public import DCH.Merger.SearchSpineSplit
public import DCH.Merger.SearchSpineFinger
import Mathlib.Tactic

/-! Cancel the end records released at a shield. The interval endpoints, including the shared vertex between the two cells, come from the old list. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {d e : Point} {dir : Bool}

theorem Line.pair (p : Line a b [x,y]) :
    a=x.1 ∧ x.2.1=y.1 ∧ b=y.2.1 := by
  cases p with
  | cons _ _ tail => exact ⟨rfl,tail.singleton⟩

theorem Near.enlarge (p : Near xs dir a b) (sub : xs⊆ys) : Near ys dir a b := by
  cases p with
  | same => exact .same _
  | shield u v meet => exact .shield (sub u) (sub v) meet

theorem trimLeft (line : Line a b xs) (pair : Line c b [x,y])
    (perm : xs.Perm (ys++[x,y])) :
    ∃pre, xs=pre++[x,y] ∧ Line a c pre ∧ Near [x,y] true c b ∧ pre.Perm ys := by
  obtain ⟨rfl,meet,rfl⟩ := pair.pair
  obtain ⟨pre,rfl,rest⟩ := pair.takeRight line fun _ m =>
    perm.mem_iff.mpr (List.mem_append_right _ m)
  exact ⟨pre,rfl,rest,.shield (by simp) (by simp) meet,(List.perm_append_right_iff _).mp perm⟩

theorem trimRight (line : Line a b xs) (pair : Line a c [x,y])
    (perm : xs.Perm ([x,y]++ys)) :
    ∃post, xs=[x,y]++post ∧ Line c b post ∧ Near [x,y] true a c ∧ post.Perm ys := by
  obtain ⟨rfl,meet,rfl⟩ := pair.pair
  obtain ⟨post,rfl,rest⟩ := pair.takeLeft line fun _ m =>
    perm.mem_iff.mpr (List.mem_append_left _ m)
  exact ⟨post,rfl,rest,.shield (by simp) (by simp) meet,(List.perm_append_left_iff _).mp perm⟩

end Spine
end DCH.Merger.ReversePatch
