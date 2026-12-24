module

public import DCH.Splitter.ProbeDynamicPop
import Mathlib.Tactic

/-! A split hands its siblings to the preceding level and rebuilds one short extreme. An empty fringe needs at most one borrow operation. Untouched middle and far subtrees are reused. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def small (d : Bool) (xs : List (Block α h)) (le : xs.length≤4) : Tower α h :=
  if e : xs=[] then .empty else tiny d ⟨xs,List.length_pos_of_ne_nil e,le⟩

theorem small_spec (d : Bool) (xs : List (Block α h)) (le : xs.length≤4) :
    view d (small d xs le)=xs ∧ bank (small d xs le)≤2 := by
  unfold small
  split
  · rename_i eq
    subst xs
    simp [view,bank]
  · exact tiny_ok d _

def repair (d : Bool) (xs : List (Block α h)) (le : xs.length≤4)
    (m : Tower α (h+1)) (far : Digit (Block α h)) : Tower α h × ℕ :=
  if e : xs=[] then
    let w := pop d m
    match w.1 with
    | none => (tiny (!d) far,w.2.2+1)
    | some z => (join d (broken d z) far w.2.1,w.2.2+1)
  else (join d ⟨xs,List.length_pos_of_ne_nil e,le⟩ far m,1)

theorem repair_spec (d : Bool) (xs : List (Block α h)) (le : xs.length≤4)
    (m : Tower α (h+1)) (far : Digit (Block α h)) :
    let z := repair d xs le m far
    view d z.1=xs++(view d m).flatMap (children d)++far.rows.reverse ∧
      z.2+bank z.1≤bank m+7 := by
  have bound := unit_le far
  unfold repair
  split
  · rename_i e
    subst xs
    have ok := pop_spec d m
    dsimp only at ok ⊢
    cases eq : (pop d m).1 <;> rw [eq] at ok
    · obtain ⟨rfl,_,_⟩ := ok.1 rfl
      have short := tiny_ok (!d) far
      have order := view_flip (!d) (tiny (!d) far)
      rw [Bool.not_not,short.1] at order
      simp only [order,pop,bank,view,List.flatMap_nil,List.nil_append]
      exact ⟨trivial,by omega⟩
    · simp only [view_join,bank_join,ok.2.1,Option.toList_some,List.singleton_append,List.nil_append,
        List.flatMap_cons]
      exact ⟨rfl,by rw [show unit (broken d _)=0 by simp [unit,broken,children]];omega⟩
  · rename_i e
    have := unit_le (⟨xs,List.length_pos_of_ne_nil e,le⟩ : Digit (Block α h))
    simp only [view_join,bank_join]
    exact ⟨trivial,by omega⟩

def many (d : Bool) : List (Block α h) → Tower α h → Tower α h × ℕ
  | [],t => (t,1)
  | x::xs,t =>
    let next := many d xs t
    let z := push d x next.1
    (z.1,z.2+next.2+1)

theorem many_spec (d : Bool) (xs : List (Block α h)) (t : Tower α h) :
    view d (many d xs t).1=xs++view d t ∧ (many d xs t).2+bank (many d xs t).1 ≤ bank t+4*xs.length+1 := by
  induction xs with
  | nil => simp [many,Nat.add_comm]
  | cons x xs ih =>
    obtain ⟨order,fee⟩ := push_spec d x (many d xs t).1
    simp only [many,order,ih.1,List.cons_append,List.length_cons]
    exact ⟨trivial,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
