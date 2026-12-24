module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Bracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open SymbolicApply PerturbCmp
namespace Scan

variable {f h : Heap} {back : Bool} {d : Line} {start stop : Word}
    {vs : List TaggedPoint} {x : Loc}

/-- For a covered locator, x is the far endpoint of its cut. -/
inductive Incident (f : Heap) (back : Bool) (x : Loc) : Loc → Loc → Prop
  | plain {y a b r s}
      (loc : f.lookup x.addr = some r) (plain : r 7 = .nil)
      (next : r (if back then 1 else 3) = .ptr y.addr)
      (other : f.lookup y.addr = some s) (pay : s 2 = .ptr y.cache)
      (order : (a,b) = if back then (x,y) else (y,x)) : Incident f back x a b
  | shortcut {c before tail} (data : f.lookup c.addr = some (cutRow c before tail))
      (far : x = if back then c.left else c.right) : Incident f back x c.left c.right

def On (lane : List Loc) (w : Word) := w = .nil ∨ ∃ x ∈ lane, w = .ptr x.addr

def Before (τ : Params) (a b : Loc) := (a.eval τ).1 < (b.eval τ).1

structure Lane (τ : Params) (f : Heap) (back : Bool) (vs : List TaggedPoint) (lane : List Loc) : Prop where
  move : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → On lane (r (link back))
  cache : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → r 2 = .ptr x.cache
  point : ∀ x ∈ lane, Shadow.Cache f x
  exposed : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → r 7 ≠ .scalar 1
  approach : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → r 7 = .nil → x.point ∈ vs →
    ∃ y ∈ lane, r (if back then 1 else 3) = .ptr y.addr ∧
      (if back then Before τ x y else Before τ y x) ∧ ∃ d, f.lookup y.addr = some d
  cuts : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → ∀ i, r 7 = .ptr i →
    ∃ c before tail, i = c.addr ∧ f.lookup c.addr = some (cutRow c before tail) ∧
      TaggedPointRow f c.left.cache c.left.point ∧ TaggedPointRow f c.right.cache c.right.point ∧
      Before τ c.left c.right

theorem cache_eq {x : Loc} {v : TaggedPoint} (a : TaggedPointRow f x.cache x.point)
    (b : TaggedPointRow f x.cache v) : x.point = v := by
  obtain ⟨r,h,p,q,t⟩ := b
  obtain ⟨_,rd,l,u,k⟩ := a
  obtain rfl := Option.some.inj (rd.symm.trans h)
  rw [l] at p;rw [u] at q;rw [k] at t
  have px : x.point.pt.1 = v.pt.1 := Word.scalar.inj p
  have py : x.point.pt.2 = v.pt.2 := Word.scalar.inj q
  have tag : (x.point.tag.code : ℝ) = v.tag.code := Word.scalar.inj t
  have ht := Tag.code_injective (Nat.cast_injective (R:=ℝ) tag)
  have eq := Prod.ext px py
  exact (congrArg₂ TaggedPoint.mk eq ht)

end Scan
end DCH.Unified.Merger.DisjointCoreTwoPhase
