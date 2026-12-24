module

public import DCH.Splitter.ProbeJoinActivation
import Mathlib.Tactic

/-! A splitter stores short fingers at both ends at every level. Interior links lead to pairs of complete binary blocks. A block carries its two extremal payload pointers, so a comparison never descends to find a separator. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

inductive Node (α : Type) : ℕ → α → α → Type
  | leaf (x : α) : Node α 0 x x
  | fork {h : ℕ} {a b c d : α} (l : Node α h a b) (r : Node α h c d) : Node α (h+1) a d

structure Block (α : Type) (h : ℕ) where
  lo : α
  hi : α
  tree : Node α h lo hi

def leaf (x : α) : Block α 0 := ⟨x,x,.leaf x⟩
def combine (x y : Block α h) : Block α (h+1) := ⟨x.lo,y.hi,.fork x.tree y.tree⟩
def both (d : Bool) (x y : Block α h) : Block α (h+1) :=
  if d then combine y x else combine x y

def split (d : Bool) : Block α (h+1) → Block α h × Block α h
  | ⟨_,_,.fork l r⟩ =>
    let x : Block α h := ⟨_,_,l⟩
    let y : Block α h := ⟨_,_,r⟩
    if d then (y,x) else (x,y)

def children (d : Bool) (b : Block α (h+1)) := [(split d b).1,(split d b).2]

@[simp] theorem children_both (d : Bool) (x y : Block α h) : children d (both d x y)=[x,y] := by
  cases d <;> rfl

theorem children_flip (d : Bool) (b : Block α (h+1)) : children (!d) b=(children d b).reverse := by
  obtain ⟨_,_,t⟩ := b
  cases t
  cases d <;> rfl

structure Digit (α : Type) where
  rows : List α
  small : 1≤rows.length ∧ rows.length≤4

inductive Tower (α : Type) : ℕ → Type
  | empty {h : ℕ} : Tower α h
  | single {h : ℕ} (x : Block α h) : Tower α h
  | tier {h : ℕ} (left right : Digit (Block α h)) (next : Tower α (h+1)) : Tower α h

def side (d : Bool) (x y : α) := if d then y else x
def join (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) : Tower α h :=
  if d then .tier r l m else .tier l r m

def view (d : Bool) : {h : ℕ} → Tower α h → List (Block α h)
  | _,.empty => []
  | _,.single x => [x]
  | _,.tier x y m => (side d x y).rows ++ (view d m).flatMap (children d) ++ (side (!d) x y).rows.reverse

theorem view_join (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    view d (join d l r m)=l.rows ++ (view d m).flatMap (children d) ++ r.rows.reverse := by
  cases d <;> rfl

theorem view_flip (d : Bool) (t : Tower α h) : view (!d) t=(view d t).reverse := by
  induction t with
  | empty => rfl
  | single => rfl
  | tier l r m ih =>
    have rev {i : ℕ} (xs : List (Block α (i+1))) :
        xs.reverse.flatMap (children (!d))=(xs.flatMap (children d)).reverse := by
      induction xs with
      | nil => rfl
      | cons x xs next =>
        simp [List.flatMap_append,next,children_flip]
    simp only [view,Bool.not_not,ih,rev,List.reverse_append,List.reverse_reverse,List.append_assoc]

def unit (xs : Digit α) := if xs.rows.length=1 ∨ xs.rows.length=4 then 1 else 0

def bank : {h : ℕ} → Tower α h → ℕ
  | _,.empty | _,.single _ => 0
  | _,.tier l r tail => unit l+unit r+bank tail

theorem bank_join (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    bank (join d l r m)=unit l+unit r+bank m := by
  cases d <;> simp [join,bank,Nat.add_comm]

theorem unit_le (x : Digit α) : unit x≤1 := by unfold unit;split <;> decide

def one (x : α) : Digit α := ⟨[x],by simp⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
