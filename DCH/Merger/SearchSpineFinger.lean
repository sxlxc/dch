module

public import DCH.Merger.SearchSpineLine
import Mathlib.Tactic

/-! A boundary guard refers to the cell starting at its point. The terminal guard refers to the permanent header. A physical read of the next or previous link implements movement to an adjacent guard. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links

def atGuard (terminal q : Point) : Ref := if q=terminal then none else some q

theorem Line.increasing (p : Line a b xs) : a=b ∨ a.1<b.1 := by
  cases p with
  | nil => exact .inl rfl
  | cons x w tail =>
    exact .inr (w.trans_le ((Line.cons x w tail).bounds List.mem_cons_self).2.2)

theorem Line.head (p : Line a b xs) (last : b=c ∨ b.1<c.1) :
    Links.first xs (atGuard c b)=atGuard c a :=
  p.locate last _ rfl

theorem Line.terminal (p : Line a b xs) :
    Links.first xs none=atGuard b a := p.locate (.inl rfl) _ (by simp)

variable {g : Store} {l r : Ref} {d e f : Point}

theorem next_guard (path : Path g l xs none) (line : Line a c xs) (m : x∈xs) :
    Edge g (atGuard c x.1) (atGuard c x.2.1) := by
  induction line generalizing l with
  | nil => cases m
  | @cons c y _ w left ih =>
    have sub := (path_cons.mp path).2
    rcases List.mem_cons.mp m with rfl|later
    · have same : atGuard c x.1=ref x := ((Line.cons x w left).terminal).symm
      rw [same,←left.terminal]
      exact sub.first_edge
    · exact ih sub later

/-- The test determining whether to move is one of the two guard
classifications already computed by the boundary pass. -/
def walk (g : Store) (right adjust : Bool) (p : Ref) : TimeM ℕ Ref := do
  TimeM.tick 1
  if adjust then
    TimeM.tick 4
    if right then return g.next (g.next p)
    else return g.prev (g.prev p)
  else return p

def fingers (g : Store) (l r : Ref) (left right : Bool) : TimeM ℕ (Ref × Ref) := do
  let a ← walk g false left l
  let b ← walk g true right r
  TimeM.tick 4
  return (g.prev a,b)

theorem fingers_paid (g : Store) (l r : Ref) (left right : Bool) :
    (fingers g l r left right).time≤14 := by
  cases left <;> cases right <;> simp [fingers,walk]

/-- A shield is two adjacent edges away from the working guard.
The arrows may be traversed in either direction. -/
inductive Near (xs : Tape) : Bool → Point → Point → Prop
  | same (p : Point) : Near xs false p p
  | shield {x y : Slot} (one : x∈xs) (two : y∈xs) (meet : x.2.1=y.1) :
      Near xs true x.1 y.2.1

variable {left right : Bool}

theorem Near.backwards (near : Near xs left b d) (line : Line a c xs) (path : Path g l xs none) :
    (walk g false left (atGuard c d)).ret=atGuard c b := by
  cases near with
  | same => rfl
  | @shield x y one two meet =>
    change g.prev (g.prev (atGuard c y.2.1))=_
    rw [(next_guard path line two).2,←meet,(next_guard path line one).2]

theorem Near.forwards (near : Near xs right d b) (line : Line a c xs) (path : Path g l xs none) :
    (walk g true right (atGuard c d)).ret=atGuard c b := by
  cases near with
  | same => rfl
  | @shield x y one two meet =>
    change g.next (g.next (atGuard c x.1))=_
    rw [(next_guard path line one).1,meet,(next_guard path line two).1]

end Spine
end DCH.Merger.ReversePatch
