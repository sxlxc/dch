module
public import DCH.Unified.Merger.SplitterFast.Ready
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def alt (x y : Word) : Word := if x = .nil then y else x
def middle (r : Record) := alt (r item1Field) (r item0Field)
def rightmost (r : Record) := alt (r item2Field) (middle r)
def lastChild (r : Record) := alt (r child3Field) (alt (r child2Field) (r child1Field))

def Link (a : Rows) (w : Word) (f : Fields) (x : Word) :=
  (w = .nil ∧ x = .nil) ∨ ∃ b r, w = .ptr b ∧ a.lookup b = some r ∧ r f = x

structure Node where
  addr : ℕ
  row : Record
  i : ℕ
  j : ℕ
  k : ℕ

def Node.w (d : Node) := Word.ptr d.addr
def Node.up (d : Node) := d.row parentField

structure Face (xs : List Item) (a : Rows) (d : Node) : Prop where
  lk : a.lookup d.addr = some d.row
  first : d.row item0Field = ptr xs d.i
  mid : middle d.row = ptr xs d.j
  last : rightmost d.row = ptr xs d.k
  hostL : Link a (ptr xs d.i) parentField d.w
  hostR : Link a (ptr xs d.k) parentField d.w
  ij : d.i ≤ d.j
  jk : d.j ≤ d.k

/-- Gaps are indexed by their two exclusive bounds. Height zero is an empty gap.
Short nodes repeat their last separator, making the two middle gaps conditional. -/
def Segment (xs : List Item) (a : Rows) : ℕ → ℕ → ℕ → Word → Word → Prop
  | 0, l, r, w, _ => w = .nil ∧ l+1 = r
  | h+1, l, r, w, p => ∃ d : Node, d.w = w ∧ d.up = p ∧ Face xs a d ∧
      Segment xs a h l d.i (d.row child0Field) w ∧
      (d.i < d.j → Segment xs a h d.i d.j (d.row child1Field) w) ∧
      (d.j < d.k → Segment xs a h d.j d.k (d.row child2Field) w) ∧
      Segment xs a h d.k r (lastChild d.row) w

variable {xs : List Item} {a : Rows} {h l r : ℕ} {w p : Word}

theorem Segment.span (g : Segment xs a h l r w p) : l + 2^h ≤ r := by
  induction h generalizing l r w p with
  | zero => rw [Segment] at g;omega
  | succ h ih =>
    rw [Segment] at g
    obtain ⟨d,_,_,f,x,_,_,y⟩ := g
    have := ih x
    have := ih y
    have := f.ij
    have := f.jk
    rw [pow_succ];omega

theorem Segment.nil_iff (g : Segment xs a h l r w p) : w = .nil ↔ h = 0 := by
  cases h with
  | zero => rw [Segment] at g;exact iff_of_true g.1 rfl
  | succ h =>
    rw [Segment] at g
    obtain ⟨d,rfl,_⟩ := g
    simp [Node.w]

structure Branch (xs : List Item) (a : Rows) (h l r : ℕ) (d : Node) : Prop where
  face : Face xs a d
  left : Segment xs a h l d.i (d.row child0Field) d.w
  innerL : d.i < d.j → Segment xs a h d.i d.j (d.row child1Field) d.w
  innerR : d.j < d.k → Segment xs a h d.j d.k (d.row child2Field) d.w
  right : Segment xs a h d.k r (lastChild d.row) d.w

theorem Segment.view (g : Segment xs a (h+1) l r w p) :
    ∃ d, d.w = w ∧ d.up = p ∧ Branch xs a h l r d := by
  rw [Segment] at g
  obtain ⟨d,rfl,eq,v,x,y,z,u⟩ := g
  exact ⟨d,rfl,eq,v,x,y,z,u⟩

theorem Branch.span {d : Node} (b : Branch xs a h l r d) :
    l+2^h ≤ d.i ∧ d.i ≤ d.j ∧ d.j ≤ d.k ∧ d.k+2^h ≤ r :=
  ⟨b.left.span,b.face.ij,b.face.jk,b.right.span⟩

def Piece (xs : List Item) (a : Rows) (h : ℕ) (p : Word) (x : Word × List Item) :=
  ∀ (pre suf : List Item), xs = pre ++ x.2 ++ suf →
    Segment xs a h pre.length (pre.length+x.2.length+1) x.1 p

theorem atPivot {pre suf : List Item} {x : Item} {b : ℕ}
    (e : xs = pre ++ x :: suf) (s : ItemStored a b x) :
    ptr xs (pre.length+1) = .ptr x.addr ∧ Link a (ptr xs (pre.length+1)) parentField (.ptr b) := by
  have addr : ptr xs (pre.length+1) = .ptr x.addr := by
    rw [e,ptr_succ,List.getElem?_append_right le_rfl];simp [optPtr]
  obtain ⟨r,lk,par,_⟩ := s
  exact ⟨addr,.inr ⟨_,_,addr,lk,par⟩⟩
