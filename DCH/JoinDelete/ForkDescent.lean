module

public import DCH.JoinDelete.ForkCascade
import Mathlib.Tactic

/-! A checked ordinary fork as the child of another native replacement.
The outgoing packet fits the same storage bound as the inner execution
whenever its rows are reserved at the time of copying. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice
open ExtractorMove (Mem)
open scoped Classical

/-- The parent's previously published locator and merger remain reachable
through the deleted child's old occurrence while the parent consumes its
answer. -/
structure ReturnSite {σ} (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (h : Storage)
    (p : Point) (below slot dir : ℕ) (cache : σ) (I : Inputs) (loc : LocatorTable) : Prop where
  up : FingerTree.Code.read h below 4=some (.ptr slot)
  locator : FingerTree.Code.read h slot 3=some (.ptr (loc.locate p))
  directory : FingerTree.Code.read h (loc.locate p) 8=some (.ptr dir)
  resident : rep (unwound h slot below) dir cache I loc

/-- Recursive caller rule for a genuine ordinary internal child. Every
single-erasure site below it selects one of its two strict subtrees.
The static space premise concerns only resident rows just before the
surviving output is copied. -/
theorem fork_descent {σ Q M} {ops : Operations σ} {d live rep cap}
    (native : Replace M ops d rep cap) (l r : Form)
    (h : Storage) (side : Bool) (c sibling : Node σ) (time units : ℕ) (cache : σ) (loc : LocatorTable)
    (v : Cell) (node childNode below dir : ℕ) (pre post : List Cell) (tag : Word)
    (parentSlot parentDir : ℕ) (parentCache : σ) (parentInputs : Inputs) (parentLoc : LocatorTable)
    (forest : Storage→TraversalState σ→Prop)
    (entry : ∀ m : Mem, m.heap=h → m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node →
      m.reg 2=.ptr v.addr → m.size≤cap →
      Site Q (CheckedRun.atForm ops live l) (CheckedRun.atForm ops live r) d live rep cap m
        side c sibling time units cache loc v node childNode below dir pre post tag)
    (reopen : ∀ b k, Replaced rep d side sibling dir node pre post v
      ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b, Extends h k → forest h b → forest k b)
    (opened : OpenSites Q (CheckedRun.atForm ops live l) (CheckedRun.atForm ops live r)
      d live rep forest cap node pre post v)
    (room : ∀ (k : Mem) b, forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap)
    (exit_ : ∀ k b,forest k b → ReturnSite rep k v.point v.addr parentSlot parentDir parentCache parentInputs parentLoc) :
    Descent (checked Q M (resume Q M)) (CheckedRun.atForm ops live (.branch false l r)) d live rep cap h
      ⟨forkAt side c sibling cache loc,time,units⟩ v.point node v.addr parentSlot parentDir parentCache parentInputs parentLoc := by
  intro m heap base root slot _ size
  obtain ⟨n,b,go,mon,step,shr,_,packet,pivot,ok,detached⟩ := checked_with_space native (entry m heap base root slot size)
    forest reopen extend_ (resume_raw native opened) l r (fun _ => cap) room
  obtain ⟨above,locator,directory,represented⟩ := exit_ _ _ ok
  exact ⟨n,b,go.mono le_rfl (max_le le_rfl le_rfl),mon,step,shr,packet,pivot,above,locator,directory,detached,represented⟩

end DCH.JoinDelete.Physical.ForkPath
