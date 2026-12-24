module

public import Batteries.Recycling.RBTree.Depth
public import Batteries.Recycling.RBTree.Lemmas
import all Batteries.Recycling.RBTree.Depth
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Costed red-black updates for the column dictionary. A visit inspects
and changes a bounded number of adjacent records, including rotations. -/

@[expose] public section
namespace DCH.Columns.Tree

open RBTree RBNode RBColor
local instance : DecidableEq RBColor := fun c d => by cases c <;> cases d <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

variable {α : Type*}

def ins (cmp : α → α → Ordering) (v : α) : RBNode α → RBNode α × ℕ
  | .nil => (.node red .nil v .nil,1)
  | .node color l x r =>
    match cmp v x with
    | .eq => (.node color l v r,1)
    | .lt =>
      let (l',n) := ins cmp v l
      (if color = red then .node red l' x r else balance1 l' x r,n+1)
    | .gt =>
      let (r',n) := ins cmp v r
      (if color = red then .node red l x r' else balance2 l x r',n+1)

def insert (cmp : α → α → Ordering) (v : α) (t : RBNode α) :=
  let (u,n) := ins cmp v t
  (if t.isRed = red then u.setBlack else u,n+1)

theorem ins_spec (cmp : α → α → Ordering) (v : α) (t : RBNode α) :
    (ins cmp v t).1 = RBNode.ins cmp v t ∧ (ins cmp v t).2 ≤ t.depth+1 := by
  induction t with
  | nil => exact ⟨rfl,le_rfl⟩
  | node c l x r hl hr =>
    cases c <;> cases e : cmp v x <;>
      simp [ins,RBNode.ins,e,hl.1,hr.1,depth] <;> omega

theorem insert_spec (cmp : α → α → Ordering) (v : α) (t : RBNode α) :
    (insert cmp v t).1 = t.insert cmp v ∧ (insert cmp v t).2 ≤ t.depth+2 := by
  have h := ins_spec cmp v t
  cases e : t.isRed <;> simp [insert,RBNode.insert,e,h.1] <;> omega

/-- Join the two subtrees of a deleted node. At each recursive descent
at least one spine gets shorter. -/
def splice : RBNode α → RBNode α → RBNode α × ℕ
  | .nil, u | u, .nil => (u,1)
  | .node red a x b, .node red c y d =>
    let (bc,n) := splice b c
    (match bc with
      | .node red l z r => .node red (.node red a x l) z (.node red r y d)
      | _ => .node red a x (.node red bc y d), n+1)
  | .node black a x b, .node black c y d =>
    let (bc,n) := splice b c
    (match bc with
      | .node red l z r => .node red (.node black a x l) z (.node black r y d)
      | _ => balLeft a x (.node black bc y d),n+1)
  | a@(.node black ..), .node red b x c =>
    let (t,n) := splice a b
    (.node red t x c,n+1)
  | .node red a x b, c@(.node black ..) =>
    let (t,n) := splice b c
    (.node red a x t,n+1)
termination_by l r => l.size + r.size

theorem splice_spec (l r : RBNode α) :
    (splice l r).1 = l.append r ∧ (splice l r).2 ≤ l.depth+r.depth+1 := by
  induction l,r using RBNode.append.induct <;>
    rw [splice.eq_def,RBNode.append.eq_def] <;>
    simp_all [depth] <;> grind

def del (cut : α → Ordering) : RBNode α → RBNode α × ℕ
  | .nil => (.nil,1)
  | .node _ l x r =>
    match cut x with
    | .lt =>
      let (l',n) := del cut l
      (if l.isBlack = black then balLeft l' x r else .node red l' x r,n+1)
    | .gt =>
      let (r',n) := del cut r
      (if r.isBlack = black then balRight l x r' else .node red l x r',n+1)
    | .eq =>
      let (t,n) := splice l r
      (t,n+1)

def erase (cut : α → Ordering) (t : RBNode α) :=
  let (u,n) := del cut t
  (u.setBlack,n+1)

theorem del_spec (cut : α → Ordering) (t : RBNode α) :
    (del cut t).1 = t.del cut ∧ (del cut t).2 ≤ 2*t.depth+1 := by
  induction t with
  | nil => exact ⟨rfl,le_rfl⟩
  | node c l x r hl hr =>
    have h := splice_spec l r
    cases e : cut x <;> cases el : l.isBlack <;> cases er : r.isBlack <;>
      simp [del,RBNode.del,e,el,er,hl.1,hr.1,h.1,depth] <;> omega

theorem erase_spec (cut : α → Ordering) (t : RBNode α) :
    (erase cut t).1 = t.erase cut ∧ (erase cut t).2 ≤ 2*t.depth+2 := by
  have h := del_spec cut t
  exact ⟨congrArg RBNode.setBlack h.1,by dsimp [erase]; omega⟩

theorem mem_append_tree (p : α) (l r : RBNode α) :
    p ∈ (l.append r).toList ↔ p ∈ l.toList ∨ p ∈ r.toList := by
  induction l,r using RBNode.append.induct <;> rw [RBNode.append.eq_def] <;>
    simp_all only [toList_node,toList_nil,List.mem_append,List.mem_cons,List.not_mem_nil] <;>
    simp_all [List.mem_append] <;> grind

end DCH.Columns.Tree
