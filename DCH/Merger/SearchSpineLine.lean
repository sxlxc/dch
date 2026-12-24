module

public import DCH.Merger.ReversePatchSize
import Mathlib.Tactic

/-! A single doubly linked list for the two kinds of search handles. Each step occupies a nonempty horizontal interval and ends at the next station, including at a change of direction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

def Ordered (xs : Tape) := xs.Pairwise (fun x y => x.1.1<y.1.1)

inductive Line : Point → Point → Tape → Prop
  | nil (a : Point) : Line a a []
  | cons {c : Point} (x : Slot) {xs : Tape}
      (w : x.1.1<x.2.1.1) (tail : Line x.2.1 c xs) :
      Line x.1 c (x::xs)

theorem Line.append (left : Line a b xs) (right : Line b c ys) : Line a c (xs++ys) := by
  induction left with
  | nil => exact right
  | cons x w _ ih => exact .cons x w (ih right)

theorem Line.bounds (line : Line a b xs) (m : x∈xs) :
    a.1≤x.1.1 ∧ x.1.1<x.2.1.1 ∧ x.2.1.1≤b.1 := by
  have width {a b : Point} {xs : Tape} (p : Line a b xs) : a.1≤b.1 := by
    induction p with
    | nil => exact le_rfl
    | cons _ w _ ih => exact w.le.trans ih
  induction line with
  | nil => cases m
  | cons y w tail ih =>
    rcases List.mem_cons.mp m with rfl|later
    · exact ⟨le_rfl,w,width tail⟩
    · exact ⟨w.le.trans (ih later).1,(ih later).2⟩

theorem Line.sorted (line : Line a b xs) : Ordered xs := by
  induction line with
  | nil => simp [Ordered]
  | cons y w tail ih =>
    exact List.pairwise_cons.mpr ⟨fun _ m => w.trans_le (tail.bounds m).1,ih⟩

theorem Ordered.unique (h : Ordered xs) : (Links.refs xs).Nodup := by
  rw [Links.refs,List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {u v} lt e => lt.ne (congrArg Prod.fst (Option.some.inj e))) h

theorem Ordered.det (o : Ordered xs) (p : Ordered ys) (perm : xs.Perm ys) : xs=ys :=
  perm.eq_of_pairwise (fun _ _ _ _ lt le => (lt.asymm le).elim) o p

theorem Line.locate (p : Line a b xs) (end_ : b=c ∨ b.1<c.1) (right : Links.Ref)
    (atEnd : right=if b=c then none else some b) :
    Links.first xs right=if a=c then none else some a := by
  cases p with
  | nil => exact atEnd
  | cons x w tail =>
    have less : x.1.1<c.1 := by
      have hi := (Line.cons x w tail).bounds List.mem_cons_self
      exact w.trans_le (hi.2.2.trans (end_.elim (fun eq => (congrArg Prod.fst eq).le) le_of_lt))
    have ne : x.1≠c := fun e => less.ne (congrArg Prod.fst e)
    simp only [ne,↓reduceIte]
    rfl

end Spine
end DCH.Merger.ReversePatch
