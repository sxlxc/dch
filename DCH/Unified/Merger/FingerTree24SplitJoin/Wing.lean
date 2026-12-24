module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BandPeel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- A nonempty side of the split stores the separator facing the pivot.
The separator is still an item row, outside the accumulated tree. -/
inductive Wing where
  | empty
  | full {h : ℕ} (t : NTree h) (sep : Item)

namespace Wing
def items (side : Bool) : Wing → List Item
  | empty => []
  | full t m => atEnd (!side) t.inOrder m

def level (d : ℕ) : Wing → List ℕ
  | empty => []
  | full t _ => t.levelAt d

def root : Wing → Word
  | empty => .nil
  | full t _ => .ptr t.rootAddr

def key : Wing → Word
  | empty => .nil
  | full _ m => .ptr m.addr

def credit : Wing → ℕ
  | empty => 0
  | full t _ => t.credit

def tall (d : ℕ) : Wing → Prop
  | empty => True
  | @full h _ _ => d ≤ h

def band (d : ℕ) (side : Bool) : Wing → Band d
  | empty => Band.empty d
  | full t m => if side then Band.single d m ++ Band.tree d t else Band.tree d t ++ Band.single d m

variable (w : Wing) (d : ℕ) (side : Bool)

@[simp] theorem band_items : (w.band d side).items = w.items side := by
  cases w <;> cases side <;> rfl

@[simp] theorem band_level (i : ℕ) : (w.band d side).level i = w.level i := by
  cases w <;> cases side <;> simp [band,level,Band.single,Band.empty,Band.tree]

@[simp] theorem band_weight : (w.band d side).weight = w.credit := by
  cases w <;> cases side <;> simp [band,credit,Band.single,Band.empty,Band.tree]

theorem down (h : w.tall (d+1)) : w.tall d := by
  cases w <;> simp [tall] at *; omega

def bound (m : Item) (w : Wing) := ∀ x ∈ w.items side, if side then m.key ≤ x.key else x.key < m.key

end Wing

def forest {h : ℕ} (d : ℕ) (l : Wing) (v : NTree h) (r : Wing) :=
  l.band d false ++ Band.tree d v ++ r.band d true

def contents {h : ℕ} (l : Wing) (v : NTree h) (r : Wing) :=
  l.items false ++ v.inOrder ++ r.items true

def credits {h : ℕ} (l : Wing) (v : NTree h) (r : Wing) :=
  l.credit + v.credit + r.credit

@[simp] theorem forest_weight {d h : ℕ} {v : NTree h} {l r : Wing} :
    (forest d l v r).weight = credits l v r := by simp [forest,credits,Band.tree]

@[simp] theorem forest_items {d h : ℕ} {v : NTree h} {l r : Wing} :
    (forest d l v r).items = contents l v r := by simp [forest,contents,Band.tree]

/-- Register convention between successive operations on the middle tree. -/
structure Cursor {h : ℕ} (l : Wing) (v : NTree h) (r : Wing) (m : Item) (g : Reg) : Prop where
  root : g rRoot = .ptr v.rootAddr
  pivot : g rItem = .ptr m.addr
  left : g rKey = l.root
  lkey : g rPay = l.key
  right : g reg4 = r.root
  rkey : g reg5 = r.key
  nil : g rNull = .nil

structure Scene {h : ℕ} (d : ℕ) (l : Wing) (v : NTree h) (r : Wing)
    (m : Item) (a : Rows) : Prop where
  live : (forest d l v r).Live a
  left : l.tall d
  right : r.tall d
  low : l.bound false m
  high : r.bound true m
  pivot : m ∈ contents l v r
