module

public import DCH.Splitter.ProbeDynamicPush
import Mathlib.Tactic

/-! Deleting an extreme leaf borrows one adjacent pair from the next level only when a digit empties. A collapsed level returns its other digit directly. The same primitive repairs a missing digit during a split. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def shrink (x : Digit α) : Option (Digit α) :=
  if h : x.rows.tail=[] then none else some ⟨x.rows.tail,by
    have := x.small
    have nz := List.length_pos_of_ne_nil h
    rw [List.length_tail] at nz ⊢
    omega⟩

def tip (x : Digit α) := x.rows.head (List.ne_nil_of_length_pos x.small.1)

theorem shrink_eq (x : Digit α) :
    match shrink x with
    | none => x.rows=[tip x] ∧ unit x=1
    | some y => x.rows=tip x::y.rows := by
  cases x with
  | mk xs ok =>
    match xs with
    | [] => simp at ok
    | [x] => exact ⟨rfl,rfl⟩
    | x::y::xs => rfl

def tiny (d : Bool) (x : Digit (Block α h)) : Tower α h :=
  match shrink x with
  | none => .single (tip x)
  | some y => join d (one (tip x)) ⟨y.rows.reverse,by simpa using y.small⟩ .empty

theorem tiny_ok (d : Bool) (x : Digit (Block α h)) :
    view d (tiny d x)=x.rows ∧ bank (tiny d x)≤2 := by
  have info := shrink_eq x
  unfold tiny
  cases eq : shrink x <;> rw [eq] at info
  · exact ⟨info.1.symm,by simp [bank]⟩
  · rw [view_join,bank_join,view,bank,List.flatMap_nil,List.append_nil,List.reverse_reverse]
    exact ⟨info.symm,by simp [unit,one];split <;> omega⟩

def broken (d : Bool) (x : Block α (h+1)) : Digit (Block α h) :=
  ⟨children d x,by simp [children]⟩

def pop (d : Bool) : {h : ℕ} → Tower α h → Option (Block α h) × Tower α h × ℕ
  | _,.empty => (none,.empty,1)
  | _,.single x => (some x,.empty,1)
  | _,.tier l r m =>
    let x := side d l r
    let y := side (!d) l r
    match shrink x with
    | some z => (some (tip x),join d z y m,1)
    | none =>
      let w := pop d m
      match w.1 with
      | some z => (some (tip x),join d (broken d z) y w.2.1,w.2.2+1)
      | none => (some (tip x),tiny (!d) y,w.2.2+1)

theorem pop_eq (d : Bool) (x y : Digit (Block α h)) (m : Tower α (h+1)) :
    pop d (join d x y m)=(match shrink x with
    | some z => (some (tip x),join d z y m,1)
    | none =>
      let w := pop d m
      match w.1 with
      | some z => (some (tip x),join d (broken d z) y w.2.1,w.2.2+1)
      | none => (some (tip x),tiny (!d) y,w.2.2+1)) := by
  cases d <;> simp only [join,pop,side,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.not_true]


theorem pop_spec (d : Bool) (t : Tower α h) :
    let v := pop d t
    (v.1=none → t=.empty ∧ v.2.1=.empty ∧ v.2.2=1) ∧
    view d t=v.1.toList++view d v.2.1 ∧ v.2.2+bank v.2.1≤bank t+4 := by
  induction t with
  | empty => simp [pop,view,bank]
  | single => simp [pop,view,bank]
  | tier l r m ih =>
    rw [tier_eq d l r m,pop_eq,view_join,bank_join]
    generalize side d l r=x,side (!d) l r=y
    have info := shrink_eq x
    cases eq : shrink x <;> rw [eq] at info
    · dsimp only at ih ⊢
      cases z : (pop d m).1 <;> rw [z] at ih
      · obtain ⟨rfl,_,_⟩ := ih.1 rfl
        have small := tiny_ok (!d) y
        have order := view_flip (!d) (tiny (!d) y)
        rw [Bool.not_not,small.1] at order
        simp only [info.1,info.2,pop,view,bank,List.flatMap_nil,List.append_nil,order]
        exact ⟨by simp,by simp,by omega⟩
      · simp only [Option.toList_some] at ih
        rw [info.1,info.2,ih.2.1]
        simp only [List.singleton_append,List.flatMap_cons,view_join,bank_join,Option.toList_some,
          List.append_assoc]
        exact ⟨by simp,rfl,by rw [show unit (broken d _) = 0 by simp [unit,broken,children]];omega⟩
    · rename_i z
      rw [info]
      simp only [view_join,bank_join,Option.toList_some]
      exact ⟨by simp,rfl,by have := unit_le z;omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
