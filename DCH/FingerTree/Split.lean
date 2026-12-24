module

public import DCH.FingerTree.Build
import Mathlib.Tactic

/-! Bulk splitting a balanced tree at a boundary. Each side is accumulated as
a forest of one level. Removing one right-hand fragment of a node visits
only siblings of the finger, and all other subtrees remain shared. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

/-- The root built on one side so far has height at most that of the next
siblings to be incorporated on the ascent. -/
structure Fringe (α : Type*) (h : ℕ) where
  root : Option (Root α)
  height : ∀ z ∈ root, z.height ≤ h

def Fringe.items (f : Fringe α h) := f.root.elim [] (fun z => z.tree.items)

def packedRoot {h} (cs : List (Tree α h)) (hs : cs.length ≤ 4) :
    {z : Fringe α (h+1) // z.items = cs.flatMap Tree.items} := by
  match cs with
  | [] => exact ⟨⟨none,by simp⟩,rfl⟩
  | [v] => exact ⟨⟨some ⟨h,v⟩,by simp⟩,by simp [Fringe.items]⟩
  | a::b::rest =>
    let s := Tree.node (a::b::rest) ⟨by simp,hs⟩
    exact ⟨⟨some ⟨h+1,s⟩,by simp⟩,rfl⟩

/-- Insert a shorter root at the extreme of a taller node. The output is
one or two nodes at exactly the original height. Only the extreme path is
visited. -/
structure Graft {α} {h k} (side : Side) (small : Tree α k) (big : Tree α h) where
  nodes : List (Tree α h)
  arity : 1 ≤ nodes.length ∧ nodes.length ≤ 2
  visits : ℕ
  visit_count : visits = h-k+1
  credit_bound : (nodes.map Tree.credit).sum ≤ small.credit+big.credit+2*(h-k)
  items : nodes.flatMap Tree.items = side.adjoin small.items big.items

def graftEqual (side : Side) {h k} (small : Tree α k) (big : Tree α h) (he : k = h) :
    Graft side small big := by
  subst h
  cases side with
  | left => exact ⟨[small,big],by simp,1,by omega,by simp,by simp [Side.adjoin]⟩
  | right => exact ⟨[big,small],by simp,1,by omega,by simp [Nat.add_comm],by simp [Side.adjoin]⟩

def graftStep {k} (side : Side) (small : Tree α k) (big : Tree α (h+1))
    (hk : k ≤ h) (step : ∀ v : Tree α h, Graft side small v) : Graft side small big := by
  let c := childAt side big.val (by have := big.property.1; intro hh; simp [hh] at *)
  let z := step c.child
  let cs := c.before++z.nodes++c.after
  have hlen := congrArg List.length c.items
  simp only [List.length_append,List.length_cons] at hlen
  have hp := big.property
  have hn := z.arity
  have hsize : cs.length = c.before.length+z.nodes.length+c.after.length := by simp [cs,Nat.add_assoc]
  have hc : cs.flatMap Tree.items = side.adjoin small.items big.items := by
    have hi := congrArg (List.flatMap Tree.items) c.items
    simp only [List.flatMap_append,List.flatMap_cons] at hi
    change big.items = _ at hi
    have he := c.endpoint
    cases side <;> simp_all [cs,Side.adjoin,z.items,List.append_assoc]
  have old := congrArg (fun list : List (Tree α h) => (list.map Tree.credit).sum) c.items
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at old
  have pieces : (cs.map Tree.credit).sum =
      (c.before.map Tree.credit).sum+(z.nodes.map Tree.credit).sum+(c.after.map Tree.credit).sum := by
    simp [cs,Nat.add_assoc]
  have hb : big.credit = degreeCredit big.val.length + (big.val.map Tree.credit).sum := rfl
  have hpz := z.credit_bound
  have hsteps := z.visit_count
  if full : cs.length ≤ 4 then
    let new := Tree.node cs ⟨by omega,full⟩
    refine ⟨[new],by simp,z.visits+1,by omega,?_,by rw [List.flatMap_singleton]; exact hc⟩
    have hc' : new.credit = degreeCredit cs.length + (cs.map Tree.credit).sum := rfl
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    have := credit_le_two cs.length
    omega
  else
    have hf : cs.length = 5 := by omega
    let a := Tree.node (cs.take 2) (by simp [hf])
    let b := Tree.node (cs.drop 2) (by simp [hf])
    refine ⟨[a,b],by simp,z.visits+1,by omega,?_,?_⟩
    · have ha : a.credit = 1+((cs.take 2).map Tree.credit).sum := by
        change degreeCredit (cs.take 2).length + _ = _
        rw [List.length_take,hf]; rfl
      have hb' : b.credit = ((cs.drop 2).map Tree.credit).sum := by
        change degreeCredit (cs.drop 2).length + _ = _
        rw [List.length_drop,hf]; exact Nat.zero_add _
      have sum : ((cs.take 2).map Tree.credit).sum+((cs.drop 2).map Tree.credit).sum =
            (cs.map Tree.credit).sum := by rw [← List.sum_append,← List.map_append,List.take_append_drop]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    change (cs.take 2).flatMap Tree.items ++ ((cs.drop 2).flatMap Tree.items ++ []) = _
    rw [List.append_nil,← List.flatMap_append,List.take_append_drop,hc]

def graft {k} (side : Side) (small : Tree α k) (h : ℕ) (big : Tree α h) (hk : k ≤ h) :
    Graft side small big :=
  if he : k = h then graftEqual side small big he else
    match h with
    | 0 => False.elim (by omega)
    | h+1 => graftStep side small big (by omega) (fun v => graft side small h v (by omega))

def Side.other : Side → Side | .left => .right | .right => .left

/-- Combine a previously assembled fringe with all the next level's siblings,
without enumerating the leaves of any sibling tree. -/
def addSiblings (side : Side) (siblings : List (Tree α h)) (n : siblings.length ≤ 3)
    (f : Fringe α h) :
    {out : Fringe α (h+1) // out.items = side.adjoin (siblings.flatMap Tree.items) f.items} := by
  cases hf : f.root with
  | none =>
    let z := packedRoot siblings (by omega)
    exact ⟨z.val,z.property.trans (by cases side <;> simp [Side.adjoin,Fringe.items,hf])⟩
  | some root =>
    have hle := f.height root (by simp [hf])
    if empty : siblings = [] then
      exact ⟨⟨f.root,fun z hz => (f.height z hz).trans (Nat.le_succ _)⟩,
        by cases side <;> simp [Side.adjoin,Fringe.items,empty]⟩
    else
      let c := childAt side.other siblings empty
      let z := graft side.other root.tree h c.child hle
      let cs := c.before++z.nodes++c.after
      have hl := congrArg List.length c.items
      simp only [List.length_append,List.length_cons] at hl
      have hn := z.arity
      have hsize : cs.length ≤ 4 := by simp [cs]; omega
      let out := packedRoot cs hsize
      refine ⟨out.val,out.property.trans ?_⟩
      have hi := congrArg (List.flatMap Tree.items) c.items
      simp only [List.flatMap_append,List.flatMap_cons] at hi
      have he := c.endpoint
      cases side <;> simp_all [cs,Fringe.items,Side.other,Side.adjoin,List.append_assoc,z.items]

/-- All siblings on the left of the path, in leaf order. -/
def Path.before {h} : Path α h → List α
  | .top => []
  | .up l _ _ out => out.before ++ l.flatMap Tree.items

/-- All siblings on the right of the path, in leaf order. -/
def Path.after {h} : Path α h → List α
  | .top => []
  | .up _ r _ out => r.flatMap Tree.items ++ out.after

theorem Path.fill_eq {h} (p : Path α h) (focus : List α) :
    p.fill focus = p.before ++ focus ++ p.after := by
  induction p generalizing focus with
  | top => simp [fill,before,after]
  | up l r hs out ih =>
    rw [fill,ih]
    simp [before,after,List.append_assoc]

structure Pieces (α : Type*) where
  partLeft : Option (Root α)
  partRight : Option (Root α)

def contents (s : Option (Root α)) := s.elim [] (fun r => r.tree.items)

def SplitResult {h} (p : Path α h) (left right : Fringe α h) :=
  {r : Pieces α // contents r.partLeft = p.before ++ left.items ∧
      contents r.partRight = right.items ++ p.after}

def splitStep (l r : List (Tree α h)) (hs : 1 ≤ l.length+r.length ∧ l.length+r.length ≤ 3)
    (out : Path α (h+1)) (left right : Fringe α h)
    (next : ∀ a b, SplitResult out a b) : SplitResult (.up l r hs out) left right := by
  let a := addSiblings .left l (by omega) left
  let b := addSiblings .right r (by omega) right
  let z := next a.val b.val
  obtain ⟨ha,hb⟩ := z.property
  refine ⟨z.val,ha.trans ?_,hb.trans ?_⟩
  · rw [a.property]; simp [Path.before,Side.adjoin,List.append_assoc]
  · rw [b.property]; simp [Path.after,Side.adjoin,List.append_assoc]

def splitUp {h} (p : Path α h) (left right : Fringe α h) : SplitResult p left right :=
  match p with
  | .top => ⟨⟨left.root,right.root⟩,by simp [Path.before,Path.after,contents,Fringe.items]⟩
  | .up l r hs out => splitStep l r hs out left right (splitUp out)

/-- Splitting at the focused leaf returns two balanced open trees, sharing
only that leaf's identity at the two facing endpoints. -/
def split (p : Path α 0) (x : α) :
    {r : Pieces α // contents r.partLeft = p.before ++ [x] ∧
      contents r.partRight = x :: p.after ∧ p.fill [x] = p.before ++ x :: p.after} :=
  let leaf : Fringe α 0 := ⟨some ⟨0,.leaf x⟩,by simp⟩
  let z := splitUp p leaf leaf
  ⟨z.val,z.property.1,z.property.2,by simp [p.fill_eq,List.append_assoc]⟩

end DCH.FingerTree
