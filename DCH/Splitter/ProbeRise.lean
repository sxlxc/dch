module

public import DCH.Splitter.ProbeFringe
import Mathlib.Tactic

/-! Two successive pairs of inward probes pay for an ascent, even when a window starts in the middle of a subtree. The second probes cross a full neighbor of width at least two to the current depth. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {color : ProtectedColoring L.n} {f : Fringe w color}

structure Shift (f : Fringe w color) where
  next : Fringe w color
  same : next.depth=f.depth
  near : f.lo≤next.lo ∧ next.hi≤f.hi
  progress : w.base+2^f.depth≤L.stop next.left ∧ L.start next.right+2^f.depth≤w.past

def shift (m : Beyond f) : Shift f := by
  have obs := m.valid.ordered
  have before := m.passed
  have inner := m.subset
  have bound := f.within
  have forward := f.forward
  cases el : t.next f.left with
  | none =>
    have := L.next_none _ el
    have := w.bounded
    omega
  | some l =>
    cases er : t.prev f.right with
    | none => have := L.prev_none _ er;omega
    | some r =>
      obtain ⟨hl,lo⟩ := L.next_some _ _ el
      obtain ⟨hr,hi⟩ := L.prev_some _ _ er
      rw [f.lh] at hl
      rw [f.rh] at hr
      have wl := L.width l
      have wr := L.width r
      rw [hl] at wl
      rw [hr] at wr
      have pos : 0<2^f.depth := by positivity
      refine ⟨⟨l,r,f.depth,hl,hr,m.lo,m.hi,m.valid,by omega,by omega,by omega⟩,
        rfl,inner,?_⟩
      change w.base+2^f.depth≤L.stop l ∧ L.start r+2^f.depth≤w.past
      omega

structure Rise (f : Fringe w color) where
  next : Fringe w color
  level : next.depth=f.depth+1
  pay : Budget w next.lo next.hi next.depth
  guards : next.lo≤color.redEnd.val ∧ color.beforeBlue.val≤next.hi

def rise (g : Shift f) (m : Beyond g.next) : Rise f := by
  let x := g.next
  have before : L.stop x.left<m.lo ∧ m.hi<L.start x.right := m.passed
  have prog : w.base+2^f.depth≤L.stop x.left ∧ L.start x.right+2^f.depth≤w.past := g.progress
  have ordered := m.valid.ordered
  have inner : x.lo≤m.lo ∧ m.hi≤x.hi := m.subset
  have within := x.within
  have across := x.across
  have forward := x.forward
  have deep : x.depth<L.rootHeight := by
    have top := L.hbound x.left
    rw [x.lh] at top
    by_contra! high
    have := L.rootCovers x.left (x.lh.trans (by omega))
    have := w.bounded
    omega
  let l := t.parent x.left
  let r := t.parent x.right
  have left := L.contains x.left
  have right := L.contains x.right
  have hl : L.height l=x.depth+1 := by
    rw [show l=t.parent x.left by rfl,L.ascends _ (x.lh ▸ deep),x.lh]
  have hr : L.height r=x.depth+1 := by
    rw [show r=t.parent x.right by rfl,L.ascends _ (x.rh ▸ deep),x.rh]
  have same : x.depth=f.depth := g.same
  refine ⟨⟨l,r,x.depth+1,hl,hr,m.lo,m.hi,m.valid,by omega,
    by dsimp only [l,r];omega,by dsimp only [l,r];omega⟩,congrArg (·+1) same,?_,m.guards⟩
  change Budget w m.lo m.hi (x.depth+1)
  rw [same]
  exact Budget.raise ordered (by omega) (by omega)

inductive Choice (f : Fringe w color) where
  | found (i : ℕ) (free : color.Uncolored i) (near : f.lo≤ i ∧ i≤f.hi+1)
  | pause (covered : ∀i,¬color.Uncolored i)
  | turn (b : SplitterTree.NodeBracket color) (level : L.height b.node=f.depth)
      (near : f.lo≤b.lo ∧ b.hi≤f.hi)
  | up (step : Rise f)

def choose (f : Fringe w color) : Choice f :=
  match look f with
  | .found i ok near => .found i ok near
  | .pause cov => .pause cov
  | .turn b level near => .turn b level near
  | .beyond m =>
    let g := shift m
    match look g.next with
    | .found i ok near => .found i ok (by have := g.near;omega)
    | .pause cov => .pause cov
    | .turn b level near => .turn b (level.trans g.same) (by have := g.near;omega)
    | .beyond n => .up (rise g n)

end Interval
end DCH.OracleArray.ProbeTree
