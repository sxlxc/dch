module

public import DCH.Splitter.ProbeDynamicBase
import Mathlib.Tactic

/-! Growing from either extreme carries a pair only on overflow. A carried pair enters the next existing level and the far digit is shared unchanged. The clock counts one bounded node operation per visited level. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def expand (d : Bool) (x : Block α h) (l : Digit (Block α h)) :
    Digit (Block α h) × Option (Block α (h+1)) :=
  if e : l.rows.length<4 then (⟨x::l.rows,by simp only [List.length_cons];omega⟩,none)
  else match l.rows with
    | a::b::c::v::_ => (⟨[x,a,b],by simp⟩,some (both d c v))
    | _ => (one x,none)

theorem expansion (d : Bool) (x : Block α h) (l : Digit (Block α h)) :
    let z := expand d x l
    z.1.rows ++ z.2.toList.flatMap (children d) = x::l.rows ∧
      (z.2=none → unit z.1 ≤ 1+unit l) ∧ (z.2≠none → 1+unit z.1≤unit l) := by
  obtain ⟨rows,ok⟩ := l
  match rows with
  | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp [expand,unit]
  | [] => simp at ok
  | _::_::_::_::_::_ => simp at ok;omega

def push (d : Bool) : {h : ℕ} → Block α h → Tower α h → Tower α h × ℕ
  | _,x,.empty => (.single x,1)
  | _,x,.single y => (join d (one x) (one y) .empty,1)
  | _,x,.tier l r m =>
    let z := expand d x (side d l r)
    let tail := match z.2 with
      | none => (m,0)
      | some p => push d p m
    (join d z.1 (side (!d) l r) tail.1,tail.2+1)

theorem tier_eq (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    Tower.tier l r m=join d (side d l r) (side (!d) l r) m := by cases d <;> rfl

theorem push_spec (d : Bool) (x : Block α h) (t : Tower α h) :
    view d (push d x t).1=x::view d t ∧ (push d x t).2+bank (push d x t).1≤bank t+3 := by
  induction t with
  | empty => exact ⟨rfl,by simp [push,bank]⟩
  | single y => simp [push,view_join,bank_join,view,bank,unit,one]
  | tier l r m ih =>
    have := expansion d x (side d l r)
    rw [push]
    dsimp only at this ⊢
    rw [view_join,bank_join,view,show bank (.tier l r m)=_ from congrArg bank (tier_eq d l r m),bank_join]
    generalize expand d x (side d l r)=z at this ⊢
    obtain ⟨u,o⟩ := z
    cases o with
    | none =>
      simp only [Option.toList_none,List.flatMap_nil,List.append_nil] at this
      exact ⟨by rw [this.1];rfl,by dsimp only;have := this.2.1 trivial;omega⟩
    | some b =>
      obtain ⟨seq,fee⟩ := ih b
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] at this
      simp only [seq,List.flatMap_cons,←List.append_assoc,this.1]
      exact ⟨rfl,by have := this.2.2 (by simp);omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
