module
public import DCH.Unified.Merger.SplitterFast.Expr
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def mode (down : Bool) : Word := if down then .scalar 1 else .scalar 0

inductive Location (xs : List Item) (a : Rows) :
    ℕ → ℕ → ℕ → Word → Word → Word → Prop
  | climb {h d e l r} (g : Climb xs a h d e l r) :
      Location xs a h l r (mode false) d.w e.w
  | down {m l r h u p z} (g : Segment xs a (h+1) l r u p)
      (depth : m+h ≤ 2*z) (margin : Margin xs.length z l r) :
      Location xs a m l r (mode true) u .nil

structure Guard {n : ℕ} (c : ProtectedColoring n) (l r : ℕ) : Prop where
  ordered : l < r
  bound : r ≤ n+1
  red : l ≤ c.beforeBlue.val
  blue : c.redEnd.val < r

structure Active (xs : List Item) (a : Rows) (v : Regs) (c : ProtectedColoring xs.length)
    (m l r : ℕ) : Prop where
  loc : Location xs a m l r (v 6) (v 7) (v 8)
  left : v 9 = ptr xs l
  right : v 10 = ptr xs r
  guard : Guard c l r

variable {xs : List Item} {a : Rows} {v : Regs} {old c : ProtectedColoring xs.length}
  {m l r : ℕ}

theorem Active.shrink (g : Active xs a v old m l r) (h : old.Shrinks c) :
    Active xs a v c m l r :=
  ⟨g.loc,g.left,g.right,g.guard.ordered,g.guard.bound,g.guard.red.trans h.2,
    lt_of_le_of_lt h.1 g.guard.blue⟩

theorem Active.bound (g : Active xs a v c m l r) :
    m ≤ 4*xs.length+4 ∧ Near xs.length m l ∧ Near xs.length m r := by
  have ord := g.guard.ordered.le
  generalize e : v 6 = b, e' : v 7 = x, e'' : v 8 = y at *
  have t := g.loc
  rw [e,e',e''] at t
  cases t with
  | climb z =>
    have u := z.bounds.2.2.2
    have := u.bound
    exact ⟨by omega,u.near le_rfl ord (by omega),u.near ord le_rfl (by omega)⟩
  | down _ dep u =>
    have := u.bound
    exact ⟨by omega,u.near le_rfl ord (by omega),u.near ord le_rfl (by omega)⟩

inductive Plan
  | ask (side : Bool) (item : Expr) (red blue : Plan)
  | jump (down : Bool) (x y low high : Expr)

def Red {n : ℕ} (c : ProtectedColoring n) (i : ℕ) := i ≤ c.redEnd.val ∧ i ≤ c.beforeBlue.val
def Blue {n : ℕ} (c : ProtectedColoring n) (i : ℕ) := c.redEnd.val < i ∧ c.beforeBlue.val < i

inductive Solves (xs : List Item) (a : Rows) (v : Regs) (c : ProtectedColoring xs.length)
    (m : ℕ) : Plan → Prop
  | ask {side e i p q} (at_ : Eval a v e (ptr xs i)) (near : Near xs.length m i)
      (valid : (0 < i ∧ i ≤ xs.length) ∨ (i = 0 ∧ side = false) ∨
        (i = xs.length+1 ∧ side = true))
      (red : Red c i → Solves xs a v c m p) (blue : Blue c i → Solves xs a v c m q) :
      Solves xs a v c m (.ask side e p q)
  | jump {b x y u z X Y l r} (ex : Eval a v x X) (ey : Eval a v y Y)
      (eu : Eval a v u (ptr xs l)) (ez : Eval a v z (ptr xs r))
      (next : (X = .nil ∧ ∀ i, ¬c.Uncolored i) ∨
        (X ≠ .nil ∧ Location xs a (m+1) l r (mode b) X Y ∧ Guard c l r)) :
      Solves xs a v c m (.jump b x y u z)

def descend (x u z : Expr) := Plan.jump true x .nil u z

theorem goDown {h t : ℕ} {w p : Word} {x u z : Expr}
    (ex : Eval a v x w) (eu : Eval a v u (ptr xs l)) (ez : Eval a v z (ptr xs r))
    (g : Segment xs a h l r w p) (red : Red c l) (blue : Blue c r)
    (bound : r ≤ xs.length+1) (depth : m+h ≤ 2*t) (margin : Margin xs.length t l r) :
    Solves xs a v c m (descend x u z) := by
  apply Solves.jump ex .nil eu ez
  cases h with
  | zero =>
    rw [Segment] at g
    refine .inl ⟨g.1,fun i h => ?_⟩
    unfold Red at red
    unfold Blue at blue
    unfold ProtectedColoring.Uncolored at h
    omega
  | succ h =>
    have ord := lt_of_le_of_lt red.1 blue.1
    exact .inr ⟨fun e => by have := g.nil_iff.mp e;omega,.down g (by omega) margin,
      ord,bound,red.2,blue.1⟩
