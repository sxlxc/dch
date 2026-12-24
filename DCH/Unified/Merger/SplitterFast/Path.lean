module
public import DCH.Unified.Merger.SplitterFast.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


/-- The two exterior spines are built together, from the root down.
A step back up recovers both extreme children and their parents. -/
inductive Ladder (xs : List Item) (a : Rows) : ℕ → Node → Node → Prop
  | top {h d} (root : Branch xs a h 0 (xs.length+1) d) : Ladder xs a h d d
  | lower {h d e D E} (up : Ladder xs a (h+1) D E)
      (left : Branch xs a h 0 D.i d) (right : Branch xs a h E.k (xs.length+1) e)
      (pl : d.up = D.w) (pr : e.up = E.w)
      (cl : D.row child0Field = d.w) (cr : lastChild E.row = e.w) : Ladder xs a h d e

variable {xs : List Item} {a : Rows} {h l r : ℕ} {d e : Node}

theorem Ladder.edges (g : Ladder xs a h d e) :
    (∃ u, u ≤ xs.length+1 ∧ Branch xs a h 0 u d) ∧
    (∃ v, Branch xs a h v (xs.length+1) e) := by
  induction g with
  | top b => exact ⟨⟨_,le_rfl,b⟩,_,b⟩
  | @lower h d e D E _ x y _ _ _ _ ih =>
    obtain ⟨⟨u,le,b⟩,_⟩ := ih
    obtain ⟨_,ij,jk,k⟩ := b.span
    exact ⟨⟨D.i,ij.trans (jk.trans ((Nat.le_add_right _ _).trans (k.trans le))),x⟩,_,y⟩

theorem Ladder.bottom (g : Ladder xs a h d e) :
    ∃ x y, Ladder xs a 0 x y ∧ Link a (firstPtr xs) parentField x.w ∧
      Link a (lastPtr xs) parentField y.w := by
  induction h generalizing d e with
  | zero =>
    obtain ⟨⟨_,_,x⟩,_,y⟩ := g.edges
    have i := x.left
    have k := y.right
    rw [Segment] at i k
    rw [←ptr_first,←ptr_last,show 1 = d.i from i.2,show xs.length = e.k by omega]
    exact ⟨d,e,g,x.face.hostL,y.face.hostR⟩
  | succ h ih =>
    obtain ⟨⟨_,_,x⟩,_,y⟩ := g.edges
    obtain ⟨D,cl,pl,L⟩ := x.left.view
    obtain ⟨E,cr,pr,R⟩ := y.right.view
    exact ih (.lower g L R pl pr cl.symm cr.symm)

def Margin (n h l r : ℕ) := h = 0 ∨ (2^(h-1) ≤ l ∧ r+2^(h-1) ≤ n+1)
def Near (n m i : ℕ) := m ≤ 2*(min (i-1) (n-(i-1))).log2+8

theorem Margin.sub {n i j : ℕ} (m : Margin n h l r) (x : l ≤ i) (y : j ≤ r) :
    Margin n h i j := by unfold Margin at *;omega

theorem Margin.near {n i m : ℕ} (a : Margin n h l r) (x : l ≤ i) (y : i ≤ r)
    (le : m ≤ 2*h+1) : Near n m i := by
  unfold Near
  by_cases z : h ≤ 1
  · omega
  have b := a.resolve_left (by omega)
  rw [show h-1 = h-2+1 by omega,pow_succ] at b
  have pos := Nat.two_pow_pos (h-2)
  have d : 2^(h-2) ≤ min (i-1) (n-(i-1)) := by omega
  have := (Nat.le_log2 (by omega : min (i-1) (n-(i-1)) ≠ 0)).mpr d
  omega

theorem Margin.bound {n : ℕ} (a : Margin n h l r) : h ≤ n+1 := by
  have := Nat.lt_two_pow_self (n:=h-1)
  unfold Margin at a;omega

def LeftEdge (xs : List Item) (a : Rows) (h : ℕ) (d : Node) (l : ℕ) :=
  (h = 0 ∧ l = 0) ∨ ∃ k, ∃ x : Node, h = k+1 ∧ d.row child0Field = x.w ∧
    Branch xs a k 0 d.i x ∧ l = x.k

def RightEdge (xs : List Item) (a : Rows) (h : ℕ) (d : Node) (r : ℕ) :=
  (h = 0 ∧ r = xs.length+1) ∨ ∃ k, ∃ x : Node, h = k+1 ∧ lastChild d.row = x.w ∧
    Branch xs a k d.k (xs.length+1) x ∧ r = x.i

structure Climb (xs : List Item) (a : Rows) (h : ℕ) (d e : Node) (l r : ℕ) : Prop where
  path : Ladder xs a h d e
  left : LeftEdge xs a h d l
  right : RightEdge xs a h e r

theorem Climb.bounds (b : Climb xs a h d e l r) :
    l < d.i ∧ e.k < r ∧ r ≤ xs.length+1 ∧ Margin xs.length h l r := by
  obtain ⟨⟨_,_,L⟩,_,R⟩ := b.path.edges
  obtain ⟨li,_,_,_⟩ := L.span
  obtain ⟨_,_,_,rk⟩ := R.span
  rcases b.left with ⟨rfl,rfl⟩|⟨k,x,rfl,_,lx,rfl⟩ <;>
    rcases b.right with ⟨eq,rfl⟩|⟨j,y,eq,_,ry,rfl⟩ <;> try omega
  · simp [Margin] at *;omega
  have : j = k := by omega
  subst j
  obtain ⟨a1,a2,a3,a4⟩ := lx.span
  obtain ⟨b1,b2,b3,b4⟩ := ry.span
  have := Nat.two_pow_pos k
  simp only [Margin,Nat.add_sub_cancel];omega
