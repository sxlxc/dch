module

public import DCH.Merger.ReversePatchRecords
import Mathlib.Tactic

/-! A doubly linked thread of reverse search handles. A point labels the cell that starts there. These are private pointer identities and no ordered lookup on labels is available. The null label is the permanent header, including for an empty thread. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links


abbrev Ref := Option Point
def ref (x : Slot) : Ref := some x.1
def refs (xs : Tape) := xs.map ref

structure Store where
  payload : Ref → Option Slot
  next : Ref → Ref
  prev : Ref → Ref

def Edge (g : Store) (i j : Ref) := g.next i=j ∧ g.prev j=i
def first (xs : Tape) (r : Ref) := ((refs xs).head?).getD r
def last (l : Ref) (xs : Tape) := ((refs xs).getLast?).getD l

def Path (g : Store) (l : Ref) (xs : Tape) (r : Ref) : Prop :=
  (l::(refs xs++[r])).IsChain (Edge g)

structure Valid (g : Store) (xs : Tape) : Prop where
  unique : (refs xs).Nodup
  live : ∀ i x,g.payload i=some x ↔ x∈xs ∧ i=ref x
  chain : Path g none xs none

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


theorem disjoint_header (xs : Tape) : none∉refs xs := by simp [refs,ref]

theorem first_mem (xs : Tape) (r : Ref) : first xs r ∈ refs xs++[r] := by
  cases xs with
  | nil => exact List.mem_cons_self
  | cons x xs => exact List.mem_cons_self

theorem last_mem (l : Ref) (xs : Tape) : last l xs ∈ l::refs xs := by
  unfold last
  cases eq : (refs xs).getLast? with
  | none => exact List.mem_cons_self
  | some i =>
    obtain ⟨ys,h⟩ := List.getLast?_eq_some_iff.mp eq
    rw [h]
    exact .tail _ (List.mem_append_right _ List.mem_cons_self)

theorem last_cons (l : Ref) (x : Slot) (xs : Tape) : last l (x::xs)=last (ref x) xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [last,refs,List.map_cons,List.getLast?_cons_cons]
    cases e : (ref y::ys.map ref).getLast? with
    | none => cases List.getLast?_eq_none_iff.mp e
    | some => rfl

theorem first_append (xs ys : Tape) (r : Ref) : first (xs++ys) r=first xs (first ys r) := by
  cases xs <;> rfl

theorem last_append (l : Ref) (xs ys : Tape) : last l (xs++ys)=last (last l xs) ys := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,last_cons,last_cons,ih]

theorem path_nil : Path g l [] r ↔ Edge g l r := by simp [Path,refs]

theorem path_cons : Path g l (x::xs) r ↔ Edge g l (ref x) ∧ Path g (ref x) xs r := by
  simp [Path,refs]

theorem Path.first_edge (p : Path g l xs r) : Edge g l (first xs r) := by
  cases xs with
  | nil => exact path_nil.mp p
  | cons => exact (path_cons.mp p).1

theorem Path.last_edge (p : Path g l xs r) : Edge g (last l xs) r := by
  induction xs generalizing l with
  | nil => exact path_nil.mp p
  | cons x xs ih =>
    rw [last_cons]
    exact ih (path_cons.mp p).2

theorem path_append : Path g l (xs++ys) r ↔
    Path g l xs (first ys r) ∧ Path g (last l xs) ys r := by
  induction xs generalizing l with
  | nil =>
    rw [List.nil_append,path_nil]
    exact ⟨fun h => ⟨h.first_edge,h⟩,fun h => h.2⟩
  | cons x xs ih =>
    rw [List.cons_append,path_cons,path_cons,last_cons,ih,and_assoc]

end Links
end DCH.Merger.ReversePatch
