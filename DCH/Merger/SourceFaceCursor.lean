module

public import DCH.Merger.SourceFace
import Mathlib.Tactic

/-! Use a pointer to either labelled row of the source edge. Check its coordinate and, if needed, one neighbor to place the cursor at the queried column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

abbrev Link := List Point × List Point

/-- These lists denote the two threads of the same reached row.
The head of the first thread is the row itself. -/
def Located (D : List Point) (p : Point) (slot : Link) : Prop :=
  ∃P Q,D=P++p::Q ∧ slot=(p::P.reverse,Q)

theorem located {p : Point} (mem : p∈D) : ∃slot,Located D p slot := by
  obtain ⟨P,Q,eq⟩ := List.append_of_mem mem
  exact ⟨_,P,Q,eq,rfl⟩

def focus (x : ℝ) (slot : Link) : Link :=
  match slot with
  | ([],_) => slot
  | (p::P,Q) =>
    if x<p.1 then (P,p::Q)
    else match Q with
    | [] => slot
    | q::R => if q.1≤x then (q::p::P,R) else slot

variable {slot : Link}

theorem focus_correct (loc : Located D p slot) (ord : D.Pairwise (fun u v => u.1<v.1))
    (before : ∀v∈D,x<v.1 → v.1<p.1 → False) (after : ∀v∈D,p.1<v.1 → v.1<x → False) :
    ∃cur : Cursor D x,focus x slot=(cur.before,cur.after) := by
  obtain ⟨P,Q,split,rfl⟩ := loc
  have order := ord
  rw [split] at order
  obtain ⟨_,right,between⟩ := List.pairwise_append.mp order
  have early (v) (m : v∈P.reverse) := between v (List.mem_reverse.mp m) p List.mem_cons_self
  have late := (List.pairwise_cons.mp right).1
  by_cases left : x<p.1
  · have lower (v) (m : v∈P.reverse) : v.1≤x :=
      le_of_not_gt (fun h => before _ (split.symm ▸ List.mem_append_left _ (List.mem_reverse.mp m)) h (early _ m))
    have upper (v) (m : v∈p::Q) : x<v.1 :=
      (List.mem_cons.mp m).elim (fun h => h.symm ▸ left) (fun h => left.trans (late _ h))
    exact ⟨⟨P.reverse,p::Q,by simpa using split,lower,upper⟩,by simp [focus,left]⟩
  have low (v) (m : v∈p::P.reverse) : v.1≤x :=
    (List.mem_cons.mp m).elim (fun h => h.symm ▸ le_of_not_gt left)
      (fun h => (early _ h).le.trans (le_of_not_gt left))
  have base : D=(p::P.reverse).reverse++Q := by simpa using split
  cases Q with
  | nil => exact ⟨⟨_,_,base,low,by simp⟩,by simp [focus,left]⟩
  | cons q R =>
    have more := (List.pairwise_cons.mp (List.pairwise_cons.mp right).2).1
    have qmem : q∈D := split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases passed : q.1≤x
    · have le : x≤q.1 := le_of_not_gt (after q qmem (late _ List.mem_cons_self))
      refine ⟨⟨q::p::P.reverse,R,?_,List.forall_mem_cons.mpr ⟨passed,low⟩,
        fun _ m => le.trans_lt (more _ m)⟩,by simp [focus,left,passed]⟩
      simpa using split
    · have high : ∀v∈q::R,x<v.1 := List.forall_mem_cons.mpr
        ⟨lt_of_not_ge passed,fun _ m => (lt_of_not_ge passed).trans (more _ m)⟩
      exact ⟨⟨_,_,base,low,high⟩,by simp [focus,left,passed]⟩

theorem contact_cursor (edge : Adjacent (upperVertices T) l r)
    (vp : p∈ClippedChain T H) (cp : Contact l r p) (cq : Contact l r q) (present : q∈B)
    (loc : Located (UpperChain (discretize T H)) p slot) :
    ∃cur : Cursor (UpperChain (discretize T H)) q.1,focus q.1 slot=(cur.before,cur.after) := by
  have hit {u} (m : u∈UpperChain (discretize T H)) : u∈ClippedChain T H := by
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using m
  exact focus_correct loc (upperChain_increasing _)
    (fun _ m => empty_between edge cq cp present vp.1 (hit m))
    (fun _ m => empty_between edge cp cq vp.1 present (hit m))

end SourceFace

end DCH.Merger
