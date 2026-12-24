module

public import DCH.Unified.Merger.SiteWorklist.Layout
public import DCH.Merger.MergeReverseBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Fusion
open DCH.Merger

/-- A nil endpoint is a temporary cut. A normal band points into the
archive of suspended splitters. Contact pointers survive fusion. -/
structure Span where
  left : Word
  right : Word
  handle : Word

def Span.row (x : Span) (next : Word) : Row :=
  ![next,x.left,x.right,x.handle,.nil,.nil,.nil,.nil,.nil,.nil]

def put (x : Span) : List Span → List Span
  | [] => [x]
  | y::ys => if x.right = .nil ∧ y.left = .nil then
      ⟨x.left,y.right,x.handle⟩::ys else x::y::ys

structure Codec (S T : Finset Point) (H : Finset Shortcut) where
  selected : SiteEnd S T H → ℕ
  contact : EdgeEquality S T H → ℕ
  saved : SiteEnd S T H → SiteEnd S T H → ℕ

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "B" => SiteBand S T H

def Codec.endpoint (c : Codec S T H) : ReverseEnd S T H → Word
  | .cut _ => .nil
  | .equality e => .ptr (c.contact e)

def Codec.pack (c : Codec S T H) : B → Span
  | .ordinary (.inverted e f) => ⟨.ptr (c.contact e),.ptr (c.contact f),.nil⟩
  | .ordinary (.normal p q) => ⟨.ptr (c.selected p),.ptr (c.selected q),.ptr (c.saved p q)⟩
  | .reversed a b => ⟨c.endpoint a,c.endpoint b,.nil⟩

theorem Codec.put_eq (c : Codec S T H) (x : B) (xs : List B) :
    put (c.pack x) (xs.map c.pack) = (x.normalize.put xs).map c.pack := by
  cases xs with
  | nil =>
    cases x with
    | ordinary b => cases b <;> rfl
    | reversed a b => cases b <;> rfl
  | cons y ys =>
    cases x with
    | ordinary b => cases b <;> cases y <;> simp [pack,SiteBand.normalize,SiteBand.put,put,endpoint]
    | reversed a b =>
      cases b with
      | equality => rfl
      | cut =>
        cases y with
        | ordinary b => cases b <;> rfl
        | reversed e f => cases e <;> rfl

inductive Link (f : Rows 10) : Word → List Span → Rows 10 → Prop
  | nil : Link f .nil [] f
  | cons {i w x xs h} (tail : Link f w xs h) (fresh : i ∉ h) :
      Link f (.ptr i) (x::xs) (h.insert i (Span.row x w))

variable {f g h : Rows 10} {p q : Word} {xs ys : List Span}

theorem Link.sub (a : Link f p xs h) {i} (m : i ∈ f) : i ∈ h := by
  induction a with
  | nil => exact m
  | cons _ _ ih => exact Finmap.mem_insert.mpr (.inr ih)

theorem Link.grow (a : Link f p xs h) {i} (n : i ∉ h) (row : Row) :
    Link (f.insert i row) p xs (h.insert i row) := by
  induction a with
  | nil => exact .nil
  | @cons j w x xs h _ fresh ih =>
    rw [Finmap.mem_insert,not_or] at n
    rw [Finmap.insert_insert_of_ne _ (Ne.symm n.1)]
    exact .cons (ih n.2) (by simp [fresh,Ne.symm n.1])

theorem Link.swap (a : Link f p xs g) (b : Link g q ys h) :
    ∃ k, Link f q ys k ∧ Link k p xs h := by
  induction b with
  | nil => exact ⟨_,.nil,a⟩
  | @cons i w y ys h _ n ih =>
    obtain ⟨k,x,z⟩ := ih
    exact ⟨_,.cons x (fun m => n (z.sub m)),z.grow n _⟩

theorem erase {i} {r : Row} (m : i ∉ h) : (h.insert i r).erase i = h := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr m]
  rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]

end Fusion

end DCH.Unified.Merger.SiteWorklist
