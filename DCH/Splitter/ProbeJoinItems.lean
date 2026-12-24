module

public import DCH.Splitter.ProbeJoinFeed
import Mathlib.Tactic

/-! The narrow builder takes exactly the last and first cached keys of the old blocks plus the fresh linked middle. End sentinels are used when an old block is empty. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


variable {α β : Type} {xs : List ℝ}

def represents (key : α → Option ℝ) (row : ℕ → α) (xs : List ℝ) : Prop :=
  key (row 0)=none ∧ ∀i,key (row (i+1))=xs[i]?

def Edge (key : α → Option ℝ) (j : SplitterJoin.Closed xs) (lo hi : α) (ys : List α) :=
  key lo=j.blocks.left.last ∧ key hi=j.blocks.right.first ∧
    ys.map key=j.blocks.fresh.map some

private theorem map_segment (key : α → Option ℝ) (row : ℕ → α) {a : ℕ} (ys : List ℝ)
    (keys : ∀i (h : i<ys.length), key (row (a+1+i))=some ys[i]) :
    (segment row (a+1) ys.length).map key=ys.map some := by
  induction ys generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have head_ : key (row (a+1))=some x := keys 0 (by simp)
    rw [List.length_cons,segment,List.map_cons,List.map_cons,head_]
    refine congrArg (some x::·) (ih (a:=a+1) ?_)
    intro i hi
    rw [show a+1+1+i=a+1+(i+1) by omega]
    exact keys (i+1) (by simp [hi])

theorem edges (key : α → Option ℝ) (row : ℕ → α) (rep : represents key row xs)
    (j : SplitterJoin.Closed xs) :
    Edge key j (row j.blocks.left.size) (row (j.stop+1))
      (segment row (j.blocks.left.size+1) j.blocks.fresh.length) := by
  have bits := rep.2
  rw [←j.contents,SplitterJoin.Blocks.items] at bits
  unfold Edge
  rw [j.stop_ok,j.blocks.left.size_ok,j.blocks.left.last_ok,j.blocks.right.first_ok]
  refine ⟨?_,?_,map_segment key row _ ?_⟩
  · cases e : j.blocks.left.tree.items with
    | nil => exact rep.1
    | cons x ys =>
      have v := bits ys.length
      rw [e,List.append_assoc,List.getElem?_append_left (by simp),List.getElem?_eq_getElem (by simp)] at v
      rw [List.getLast?_eq_getElem?]
      simpa using v
  · rw [bits,←List.length_append,List.getElem?_append_right (by exact le_rfl),Nat.sub_self]
    cases j.blocks.right.tree.items <;> rfl
  · intro i hi
    rw [show j.blocks.left.tree.items.length+1+i=j.blocks.left.tree.items.length+i+1 by omega,
      bits,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi,List.getElem?_eq_getElem hi]

def keyOf (coord : α → ℝ) : Item α β → Option ℝ
  | .real x _ => some (coord x)
  | _ => none

theorem represents_slice (sl : Slice α) (label : ℕ → β) (coord : α → ℝ)
    (eq : xs=sl.items.map coord) :
    represents (keyOf coord) (tagged sl label) xs := by
  subst xs
  refine ⟨rfl,?_⟩
  intro i
  by_cases lt : i<sl.size
  · rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using lt),sl.atIndex i lt]
    simp [tagged,keyOf,lt]
  · rw [List.getElem?_map,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lt)]
    simp [tagged,keyOf,lt]

end DCH.OracleArray.ProbeTree.Junction
