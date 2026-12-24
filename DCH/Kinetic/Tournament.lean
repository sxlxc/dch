module

public import DCH.Kinetic.Query

/-! A fixed-capacity tournament for one epoch. Reading the next expiration
costs one root access. A handle update, or locating the winning leaf, visits
one root-to-leaf path. Infinite expiration also represents a vacant slot. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic.Tournament

open Cslib.Algorithms.Lean

inductive Route : ℕ → Type
  | endPath : Route 0
  | left {h} : Route h → Route (h+1)
  | right {h} : Route h → Route (h+1)
deriving DecidableEq

inductive Tree : ℕ → Type
  | leaf : WithTop ℝ → Tree 0
  | node {h} : WithTop ℝ → Tree h → Tree h → Tree (h+1)

def key {h} : Tree h → WithTop ℝ
  | .leaf e | .node e _ _ => e

def branch {h} (l r : Tree h) : Tree (h+1) := .node (min (key l) (key r)) l r

def Valid {h} : Tree h → Prop
  | .leaf _ => True
  | .node e l r => e = min (key l) (key r) ∧ Valid l ∧ Valid r

theorem branch_valid {h} {l r : Tree h} (hl : Valid l) (hr : Valid r) : Valid (branch l r) :=
  ⟨rfl,hl,hr⟩

/-- One cell per leaf and one per internal comparison. -/
def vacant : (h : ℕ) → Tree h
  | 0 => .leaf ⊤
  | h+1 => branch (vacant h) (vacant h)

def cells {h} : Tree h → ℕ
  | .leaf _ => 1
  | .node _ l r => cells l + cells r + 1

theorem cells_eq {h} (q : Tree h) : cells q + 1 = 2*2^h := by
  induction q with
  | leaf => rfl
  | node _ _ _ hl hr => simp only [cells,pow_succ]; omega

theorem vacant_valid (h : ℕ) : Valid (vacant h) := by
  induction h with
  | zero => trivial
  | succ h ih => exact branch_valid ih ih

def read {h} : Tree h → Route h → WithTop ℝ
  | .leaf e,.endPath => e
  | .node _ l _,.left i => read l i
  | .node _ _ r,.right i => read r i

@[simp] theorem read_vacant {h} (i : Route h) : read (vacant h) i = ⊤ := by induction i <;> first | rfl | assumption

/-- Path copying counts reads, key comparison, allocation and writes by a
fixed charge at each visited node. Untouched child pointers are shared. -/
def edit {h} : Tree h → Route h → WithTop ℝ → TimeM ℕ (Tree h)
  | .leaf _,.endPath,e => ⟨.leaf e,1⟩
  | .node _ l r,.left i,e => let s := edit l i e; ⟨branch s.ret r,s.time+6⟩
  | .node _ l r,.right i,e => let s := edit r i e; ⟨branch l s.ret,s.time+6⟩

theorem edit_time {h} (q : Tree h) (i : Route h) (e) : (edit q i e).time = 6*h+1 := by
  induction i with
  | endPath => cases q; rfl
  | left i ih => cases q; simp [edit,ih,Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
  | right i ih => cases q; simp [edit,ih,Nat.mul_add,Nat.add_comm,Nat.add_left_comm]

theorem edit_valid {h} (q : Tree h) (v : Valid q) (i : Route h) (e) : Valid (edit q i e).ret := by
  induction i with
  | endPath => cases q; trivial
  | left i ih => cases q; exact branch_valid (ih _ v.2.1) v.2.2
  | right i ih => cases q; exact branch_valid v.2.1 (ih _ v.2.2)

theorem read_edit {h} (q : Tree h) (i j : Route h) (e) :
    read (edit q i e).ret j = (if j = i then e else read q j) := by
  induction i with
  | endPath => cases q; cases j; simp [edit,read]
  | left i ih => cases q; cases j <;> simp [edit,read,branch,ih]
  | right i ih => cases q; cases j <;> simp [edit,read,branch,ih]

theorem key_le {h} (q : Tree h) (v : Valid q) (i : Route h) : key q ≤ read q i := by
  induction i with
  | endPath => cases q; rfl
  | left i ih => cases q; exact v.1 ▸ (min_le_left ..).trans (ih _ v.2.1)
  | right i ih => cases q; exact v.1 ▸ (min_le_right ..).trans (ih _ v.2.2)

/-- Descend through winning comparisons; ties consistently favor the left. -/
def winner {h} : Tree h → TimeM ℕ (Route h)
  | .leaf _ => ⟨.endPath,1⟩
  | .node _ l r =>
    if key l ≤ key r then let w := winner l; ⟨.left w.ret,w.time+4⟩
    else let w := winner r; ⟨.right w.ret,w.time+4⟩

theorem winner_spec {h} (q : Tree h) (v : Valid q) :
    read q (winner q).ret = key q ∧ (winner q).time = 4*h+1 := by
  induction q with
  | leaf => exact ⟨rfl,rfl⟩
  | node e l r hl hr =>
    obtain ⟨kl,tl⟩ := hl v.2.1
    obtain ⟨kr,tr⟩ := hr v.2.2
    have hk := v.1
    by_cases hc : key l ≤ key r
    · simp only [winner,ite_eq_left hc,read]
      exact ⟨kl.trans (by change key l = e; rw [hk,min_eq_left hc]),by omega⟩
    · simp only [winner,ite_eq_right hc,read]
      exact ⟨kr.trans (by change key r = e; rw [hk,min_eq_right (le_of_not_ge hc)]),by omega⟩

def due (u : ℝ) {h} : Tree h → ℕ
  | .leaf e => if e ≤ ↑u then 1 else 0
  | .node _ l r => due u l + due u r

theorem due_edit {h} (u : ℝ) (q : Tree h) (i : Route h) (e : WithTop ℝ)
    (before : read q i ≤ ↑u) (after : ↑u < e) :
    due u (edit q i e).ret + 1 = due u q := by
  induction i with
  | endPath => cases q; simpa [edit,due,after.not_ge,read] using (by simpa only [read] using before)
  | left i ih =>
    cases q; simp only [edit,branch,due]; have hh := ih _ before; omega
  | right i ih =>
    cases q; simp only [edit,branch,due]; have hh := ih _ before; omega

end DCH.Kinetic.Tournament
