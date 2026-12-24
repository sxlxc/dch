module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

/-! Local updates on the path above a leaf of a (2,4)-tree. A zipper contains
each ancestor's siblings in order. An update stops as soon as the changed node
fits its parent. Unvisited ancestors remain in the zipper. -/

@[expose] public section
namespace DCH.FingerTree

def Tree (α : Type u) : ℕ → Type u
  | 0 => α
  | h+1 => {cs : List (Tree α h) // 2 ≤ cs.length ∧ cs.length ≤ 4}

def Tree.leaf {α : Type*} (x : α) : Tree α 0 := x

def Tree.node {α : Type*} {h : ℕ} (cs : List (Tree α h))
    (ha : 2 ≤ cs.length ∧ cs.length ≤ 4) : Tree α (h+1) := ⟨cs,ha⟩

def degreeCredit (d : ℕ) := if d = 4 then 2 else if d = 2 then 1 else 0

def Tree.items {α : Type*} : {h : ℕ} → Tree α h → List α
  | 0, x => [x]
  | _+1, cs => cs.val.flatMap Tree.items

def Tree.credit {α : Type*} : {h : ℕ} → Tree α h → ℕ
  | 0, _ => 0
  | _+1, cs => degreeCredit cs.val.length + (cs.val.map Tree.credit).sum

inductive Path (α : Type*) : ℕ → Type _
  | top {h} : Path α h
  | up {h} (left right : List (Tree α h)) (siblings : 1 ≤ left.length+right.length ∧
      left.length+right.length ≤ 3) (outer : Path α (h+1)) : Path α h

/-- Contents after filling the hole with `xs`. -/
def Path.fill {α h} (p : Path α h) (xs : List α) : List α :=
  match p with
  | .top => xs
  | .up l r _ out => out.fill (l.flatMap Tree.items ++ xs ++ r.flatMap Tree.items)

/-- All potential outside the hole, including that of the parent. -/
def Path.credit {α h} (p : Path α h) : ℕ :=
  match p with
  | .top => 0
  | .up l r _ out => degreeCredit (l.length+r.length+1) +
      (l.map Tree.credit).sum + (r.map Tree.credit).sum + out.credit

structure Cursor (α : Type*) where
  height : ℕ
  focus : Tree α height
  path : Path α height

def Cursor.items {α} (s : Cursor α) := s.path.fill s.focus.items
def Cursor.credit {α} (s : Cursor α) := s.path.credit + s.focus.credit

/-- Replace one node by two. `oldCredit` of the replaced node is accounted
for by the caller. Each level constructs at most two bounded-arity records. -/
def grow {α h} (p : Path α h) (a b : Tree α h) : Cursor α × ℕ :=
  match p with
  | .top => (⟨h+1,.node [a,b] (by simp),.top⟩,1)
  | .up l r hs out =>
    let cs := l++[a,b]++r
    if fits : cs.length ≤ 4 then
      (⟨h+1,.node cs ⟨by simp [cs]; omega,fits⟩,out⟩,1)
    else
      have five : cs.length = 5 := by simp [cs] at *; omega
      let v := Tree.node (cs.take 2) (by simp [five])
      let w := Tree.node (cs.drop 2) (by simp [five])
      let z := grow out v w
      (z.1,z.2+1)

private theorem map_credit_split {α h} (cs : List (Tree α h)) :
    ((cs.take 2).map Tree.credit).sum + ((cs.drop 2).map Tree.credit).sum = (cs.map Tree.credit).sum := by
  rw [← List.sum_append,← List.map_append,List.take_append_drop]

theorem grow_spec {α h} (p : Path α h) (a b : Tree α h) :
    (grow p a b).1.items = p.fill (a.items++b.items) ∧
    (grow p a b).2 + (grow p a b).1.credit ≤ p.credit + a.credit + b.credit + 3 := by
  induction p with
  | top =>
    simp [grow,Tree.node,Cursor.items,Cursor.credit,Tree.items,Tree.credit,Path.fill,Path.credit,degreeCredit]
    omega
  | up l r hs out ih =>
    let cs := l++[a,b]++r
    have len : cs.length = l.length+r.length+2 := by simp [cs]; omega
    have ic : cs.flatMap Tree.items = l.flatMap Tree.items ++ (a.items++b.items) ++ r.flatMap Tree.items := by
      simp [cs,List.append_assoc]
    have pc : (cs.map Tree.credit).sum = (l.map Tree.credit).sum + a.credit + b.credit + (r.map Tree.credit).sum := by
      simp [cs]; omega
    rw [grow]
    split
    next fits =>
      have four : cs.length ≤ 4 := fits
      have dh : degreeCredit cs.length ≤ degreeCredit (l.length+r.length+1)+2 := by
        simp only [degreeCredit]; split <;> split <;> omega
      refine ⟨?_,?_⟩
      · change out.fill (cs.flatMap Tree.items) = _
        rw [ic]; rfl
      · change 1 + (out.credit + (degreeCredit cs.length + (cs.map Tree.credit).sum)) ≤ _
        rw [pc]
        simp only [Path.credit]
        omega
    next full =>
      have five : cs.length = 5 := by change ¬ cs.length ≤ 4 at full; omega
      have hv : (cs.take 2).length = 2 := by simp [five]
      have hw : (cs.drop 2).length = 3 := by simp [five]
      let v := Tree.node (cs.take 2) (by simp [hv])
      let w := Tree.node (cs.drop 2) (by simp [hw])
      obtain ⟨hh,hp⟩ := ih v w
      refine ⟨?_,?_⟩
      · change (grow out v w).1.items = _
        rw [hh]
        change out.fill ((cs.take 2).flatMap Tree.items ++ (cs.drop 2).flatMap Tree.items) = _
        rw [← List.flatMap_append,List.take_append_drop,ic]
        rfl
      · change (grow out v w).2 + 1 + (grow out v w).1.credit ≤ _
        have hpar : l.length+r.length+1 = 4 := by omega
        have ht := map_credit_split cs
        have hvp : v.credit = 1+((cs.take 2).map Tree.credit).sum := by
          change degreeCredit (cs.take 2).length + _ = _
          rw [hv]; rfl
        have hwp : w.credit = ((cs.drop 2).map Tree.credit).sum := by
          change degreeCredit (cs.drop 2).length + _ = _
          rw [hw]; exact Nat.zero_add _
        rw [hvp,hwp] at hp
        simp only [Path.credit,hpar]
        change _ ≤ 2 + _ + _ + _ + _ + _ + 3
        omega

/-- Insert a neighbor on the right of a leaf finger. The returned zipper
may focus an ancestor after repairing the path. -/
def insertRight {α} (p : Path α 0) (x y : α) : Cursor α × ℕ := grow p (.leaf x) (.leaf y)

theorem insertRight_spec {α} (p : Path α 0) (x y : α) :
    (insertRight p x y).1.items = p.fill [x,y] ∧
    (insertRight p x y).2 + (insertRight p x y).1.credit ≤
      (Cursor.mk 0 (.leaf x) p).credit+3 := by
  simpa [insertRight,Cursor.credit,Tree.credit,Tree.items,Tree.leaf] using grow_spec p (.leaf x) (.leaf y)

end DCH.FingerTree
