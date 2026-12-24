module

public import DCH.IntervalTree.Owners
import Mathlib.Tactic

/-! The insertion-only endpoint B-tree in §3.6.2. Degree g is an epoch
parameter. A root may have as few as two children. Every other internal
node has between g and 2g children, and all leaves have the same depth. -/

@[expose] public section
namespace DCH.IntervalTree.BTree
variable {α : Type*}

def Tree (α : Type u) (g : ℕ) : ℕ → Type u
  | 0 => α
  | n+1 => {ts : List (Tree α g n) // g ≤ ts.length ∧ ts.length ≤ 2*g}

def leaves {g} : {height : ℕ} → Tree α g height → List α
  | 0,key => [key]
  | _+1,t => t.val.flatMap leaves

/-- Root occupancy uses the special lower bound of two. -/
inductive Root (α : Type u) (g : ℕ)
  | empty
  | one (key : α)
  | node {h : ℕ} (children : List (Tree α g h)) (arity : 2 ≤ children.length ∧ children.length ≤ 2*g)

def Root.keys {g} : Root α g → List α
  | .empty => []
  | .one x => [x]
  | .node cs _ => cs.flatMap leaves

/-- An open path contains the siblings of the focused node. The number of
sibling records is bounded even though g is not a machine constant. -/
inductive Path (α : Type u) (g : ℕ) : ℕ → Type u
  | top (left right : List (Tree α g h)) (degree : 2 ≤ left.length+1+right.length ∧
      left.length+1+right.length ≤ 2*g) : Path α g h
  | up (left right : List (Tree α g h)) (degree : g ≤ left.length+1+right.length ∧
      left.length+1+right.length ≤ 2*g) (parent : Path α g (h+1)) : Path α g h

def Path.close {g h} : Path α g h → Tree α g h → Root α g
  | .top l r degree,t => .node (l++t::r) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using degree)
  | .up l r degree outer,t =>
    outer.close ⟨l++t::r,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using degree⟩

def Path.keys {g h} : Path α g h → List α → List α
  | .top l r _,ks => l.flatMap leaves ++ ks ++ r.flatMap leaves
  | .up l r _ outer,ks => outer.keys (l.flatMap leaves ++ ks ++ r.flatMap leaves)

theorem close_keys {g h} (p : Path α g h) (v : Tree α g h) : (p.close v).keys = p.keys (leaves v) := by
  induction p with
  | top => simp [Path.close,Root.keys,Path.keys,List.append_assoc]
  | up l r d outer ih =>
    rw [Path.close]
    refine (ih ⟨l++v::r,?_⟩).trans ?_
    · simp [Path.keys,leaves,List.append_assoc]

/-- Height is measured up from the endpoint leaves. Recording split heights
lets us count changes to secondaries at each level over a sequence. -/
structure Inserted (α : Type*) (g : ℕ) where
  tree : Root α g
  splitHeights : List ℕ

def halves {g h} (cs : List (Tree α g h)) (n : cs.length = 2*g+1) (hg : 2 ≤ g) :
    Tree α g (h+1) × Tree α g (h+1) :=
  (⟨cs.take g,by simp [n]; omega⟩,⟨cs.drop g,by simp [n]; omega⟩)

theorem halves_keys {g h} (cs : List (Tree α g h)) (n : cs.length = 2*g+1) (hg : 2 ≤ g) :
    leaves (halves cs n hg).1 ++ leaves (halves cs n hg).2 = cs.flatMap leaves := by
  change (cs.take g).flatMap leaves ++ (cs.drop g).flatMap leaves = _
  rw [←List.flatMap_append,List.take_append_drop]

/-- Split upwards only as long as the parent overflows. The slot containing
an unsplit parent stays in the path returned to its caller. -/
def insertPair {g h} (hg : 2 ≤ g) (path : Path α g h) (a b : Tree α g h) : Inserted α g :=
  match path with
  | .top l r degree =>
    let cs := l++a::b::r
    if fit : cs.length ≤ 2*g then ⟨.node cs ⟨by simp [cs]; omega,fit⟩,[]⟩
    else
      have n : cs.length = 2*g+1 := by simp [cs] at *; omega
      let (x,y) := halves cs n hg
      ⟨.node [x,y] (by simp; omega),[h+1]⟩
  | .up l r degree outer =>
    let cs := l++a::b::r
    if fit : cs.length ≤ 2*g then
      ⟨outer.close ⟨cs,by simp [cs] at *; omega,fit⟩,[]⟩
    else
      have n : cs.length = 2*g+1 := by simp [cs] at *; omega
      let (x,y) := halves cs n hg
      let above := insertPair hg outer x y
      ⟨above.tree,(h+1)::above.splitHeights⟩

theorem insertPair_keys {g h} (hg : 2 ≤ g) (path : Path α g h) (a b : Tree α g h) :
    (insertPair hg path a b).tree.keys = path.keys (leaves a ++ leaves b) := by
  induction path with
  | top l r deg =>
    rw [insertPair]
    dsimp only
    split
    · simp [Root.keys,Path.keys,List.append_assoc]
    · simp [Root.keys,Path.keys,halves_keys,List.append_assoc]
  | up l r deg outer ih =>
    rw [insertPair]
    dsimp only
    split
    · rename_i fits
      let cs : Tree α g (_+1) := ⟨l++a::b::r,by simp at *; omega,fits⟩
      refine (close_keys outer cs).trans ?_
      simp [cs,Path.keys,leaves,List.append_assoc]
    · rw [ih,halves_keys]; simp [Path.keys,List.append_assoc]

/-- Minimum branching implies a uniform per-height bound on non-root
node counts, independently of the order of past node splits. -/
theorem weight {g : ℕ} {h : ℕ} (t : Tree α g h) : g^h ≤ (leaves t).length := by
  induction h with
  | zero => exact le_refl 1
  | succ h ih =>
    have sub := List.sum_le_sum (l := t.val) (f := fun _ => g^h) (g := fun u => (leaves u).length)
      (fun v _ => ih v)
    simp only [List.map_const',List.sum_replicate_nat] at sub
    rw [leaves,List.length_flatMap]
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ t.property.1).trans (by simpa [Nat.mul_comm] using sub)

end DCH.IntervalTree.BTree
