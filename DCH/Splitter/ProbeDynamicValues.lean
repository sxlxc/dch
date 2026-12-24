module

public import DCH.Splitter.ProbeDynamicCutRun
import Mathlib.Tactic

/-! Connect every cached separator to its last live leaf in the requested orientation. A single prefix invariant describes a monotone bit on every subrange reached during a threshold search. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def Block.values (d : Bool) : {h : ℕ} → Block α h → List α
  | 0,b => [b.lo]
  | _+1,b => (split d b).1.values d ++ (split d b).2.values d

def Block.last (d : Bool) (b : Block α h) := if d then b.lo else b.hi

theorem Block.width (d : Bool) (b : Block α h) : (b.values d).length=2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [values,List.length_append,ih,ih,pow_succ,Nat.mul_two]

theorem Block.last_eq (d : Bool) (b : Block α h) :
    (b.values d).getLast?=some (b.last d) := by
  induction h with
  | zero =>
    obtain ⟨_,_,t⟩ := b
    cases t
    cases d <;> rfl
  | succ h ih =>
    rw [values,List.getLast?_append,ih,ih]
    obtain ⟨_,_,t⟩ := b
    cases t
    cases d <;> rfl

def values (d : Bool) (t : Tower α h) := (view d t).flatMap (Block.values d)

theorem widths (d : Bool) (xs : List (Block α h)) :
    (xs.flatMap (Block.values d)).length=2^h*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,Block.width,ih,List.length_cons,
      Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem values_join (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    values d (join d l r m)=l.rows.flatMap (Block.values d) ++
      (values d m ++ r.rows.reverse.flatMap (Block.values d)) := by
  have ordered (xs : List (Block α (h+1))) :
      (xs.flatMap (children d)).flatMap (Block.values d)=xs.flatMap (Block.values d) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]
      simp only [children,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      conv_rhs => rw [Block.values]
  simp only [values,view_join,List.flatMap_append,ordered,List.append_assoc]

structure Prefix (test : α → Bool) (xs : List α) (n : ℕ) : Prop where
  fits : n≤xs.length
  bit : ∀i (h : i<xs.length),test xs[i]=true ↔ i<n

variable {test : α → Bool} {xs ys : List α} {n : ℕ}

theorem Prefix.parts (ok : Prefix test (xs++ys) n) :
    Prefix test xs (min n xs.length) ∧ Prefix test ys (n-xs.length) := by
  have le := ok.fits
  rw [List.length_append] at le
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro i h
    have := ok.bit i (by rw [List.length_append];omega)
    rw [List.getElem_append_left h] at this
    exact this.trans (by omega)
  · intro i h
    have := ok.bit (xs.length+i) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    exact this.trans (by omega)

theorem Prefix.last {b : Block α h} {d : Bool} (ok : Prefix test (b.values d) n) :
    test (b.last d)=true ↔ n=2^h := by
  have count := b.width d
  have pos : 0<(b.values d).length := by rw [count];positivity
  have last_ := b.last_eq d
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last_
  have end_ := ok.bit ((b.values d).length-1) (by omega)
  rw [Option.some.inj last_] at end_
  have := ok.fits
  exact end_.trans (by omega)

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
