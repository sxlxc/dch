module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessBranch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open SplitterFast (fastSplitter)
open TieBookWrapper (Heap Row Split)
open scoped Classical

structure Frame (u : State) (lane : List Loc) (z : SiteData) (p q l r w : Word)
    (f : Heap) : Prop where
  cur : saved u anchor = .ptr z.addr
  closed : saved u (arg 1) = {z with closed := true}.flags
  opened : saved u (arg 4) = {z with closed := false}.flags
  zero : saved u (arg 9) = .nil
  tail : saved u (arg 8) = w
  split : Split u.heap z.storage f
  detached : Archive.Detached f z
  head : f.lookup z.addr = some (siteRow z p q l r)
  reads : Reads (f.erase z.addr) lane z
  tree : if z.closed then ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
    else ∃ n, FingerTree24SplitJoin.Rep z.handle p q z.entries n z.storage ∧
      z.splitterPhi = fastSplitter.openPhi z.entries n

open PerturbCmp Direct
variable {s : State} {f : Heap} {lane : List Loc} {z : SiteData} {l r : Word}

theorem divide {xs ys : List TaggedPoint} {c : ProtectedColoring z.entries.length}
    (cur : Cursors (f.erase z.addr) l r xs ys)
    (plain : z.owner = none) (flag : saved s (arg 4) = {z with closed := false}.flags)
    (reads : Reads (f.erase z.addr) lane z)
    (pivots : ∀ i x, c.Uncolored i → (z.entries.drop (i-1)).head? = some x →
      ∃ v a b, x.2 = .ptr v.cache ∧ ShadowNeighbors lane v (some b) (some a)) :
    CanDivide s z c f l r (xs.length + ys.length) lane := by
  intro i x hit key
  obtain ⟨v,a,b,eq,at_⟩ := pivots i x hit key
  obtain ⟨right,left⟩ := reads.faces at_
  exact ⟨_,_,⟨plain,flag,cur.left,cur.right,v,a,b,eq,left,right,at_⟩,by simp⟩

end DCH.Unified.Merger.TwoPhaseEngine.Access
