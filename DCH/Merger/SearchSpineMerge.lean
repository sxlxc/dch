module

public import DCH.Merger.SearchSpineLine
import Mathlib.Tactic

/-! Merge two ordered streams of search descriptors with one cursor per stream. A step reads the heads, tests their order, advances one pointer and emits one cell. No comparison is made on search states. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

def Ahead (x : Slot) : Tape → Prop
  | [] => True
  | y::_ => x.1.1<y.1.1

inductive Merge : Tape → Tape → Tape → ℕ → Prop
  | done : Merge [] [] [] 2
  | left {x : Slot} {xs ys zs : Tape} {t : ℕ}
      (test : Ahead x ys) (tail : Merge xs ys zs t) :
      Merge (x::xs) ys (x::zs) (t+14)
  | right {y : Slot} {xs ys zs : Tape} {t : ℕ}
      (test : Ahead y xs) (tail : Merge xs ys zs t) :
      Merge xs (y::ys) (y::zs) (t+14)

theorem Merge.paid (run : Merge xs ys zs t) :
    t=14*zs.length+2 ∧ zs.Perm (xs++ys) := by
  induction run with
  | done => exact ⟨rfl,List.Perm.refl _⟩
  | left _ _ ih =>
    exact ⟨by rw [List.length_cons,ih.1];omega,ih.2.cons _⟩
  | right _ _ ih =>
    exact ⟨by rw [List.length_cons,ih.1];omega,(ih.2.cons _).trans List.perm_middle.symm⟩

theorem minimum (low : Ordered (x::xs)) (m : y∈x::xs) :
    y=x ∨ x.1.1<y.1.1 :=
  (List.mem_cons.mp m).imp_right ((List.pairwise_cons.mp low).1 _)

theorem first_of_left (l : Ordered xs) (out : Ordered (z::zs))
    (perm : (z::zs).Perm (xs++ys)) (occurs : z∈xs) :
    ∃rs,xs=z::rs ∧ Ahead z ys ∧ zs.Perm (rs++ys) := by
  cases xs with
  | nil => cases occurs
  | cons x xs =>
    have some_ : x∈z::zs := perm.mem_iff.mpr (List.mem_append_left _ List.mem_cons_self)
    have same : z=x := (minimum l occurs).resolve_right fun h =>
      (minimum out some_).elim (fun eq => h.ne (congrArg (fun x : Slot => x.1.1) eq)) (fun h' => h.asymm h')
    subst x
    have rest : zs.Perm (xs++ys) := perm.cons_inv
    refine ⟨xs,rfl,?_,rest⟩
    cases ys with
    | nil => exact trivial
    | cons y ys =>
      exact (List.pairwise_cons.mp out).1 y
        (rest.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self))

theorem merge (left : Ordered xs) (right : Ordered ys) (out : Ordered zs)
    (perm : zs.Perm (xs++ys)) : ∃t,Merge xs ys zs t := by
  induction zs generalizing xs ys with
  | nil =>
    have len := perm.length_eq
    rw [List.length_nil,List.length_append] at len
    have both : xs.length=0 ∧ ys.length=0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp both.1
    obtain rfl := List.length_eq_zero_iff.mp both.2
    exact ⟨2,.done⟩
  | cons z zs ih =>
    have m := perm.mem_iff.mp List.mem_cons_self
    have ordered := (List.pairwise_cons.mp out).2
    rcases List.mem_append.mp m with l|r
    · obtain ⟨rs,rfl,ahead,e⟩ := first_of_left left out perm l
      obtain ⟨t,run⟩ := ih (List.pairwise_cons.mp left).2 right ordered e
      exact ⟨_,.left ahead run⟩
    · obtain ⟨rs,rfl,ahead,e⟩ := first_of_left right out (perm.trans List.perm_append_comm) r
      obtain ⟨t,run⟩ := ih left (List.pairwise_cons.mp right).2 ordered (e.trans List.perm_append_comm)
      exact ⟨_,.right ahead run⟩

end Spine
end DCH.Merger.ReversePatch
