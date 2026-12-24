module
public import DCH.Unified.Merger.TwoPhaseEngine.RefinePause
public import DCH.Unified.Merger.TwoPhaseEngine.WalkGeneral
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

namespace Refine
open ColumnRay

def childShot (s : Splitter.Mem) (back : Bool) (z : SiteData) (v n : Loc) (i j k : ℕ) :
    ColumnRay.Shot :=
  ⟨Divide.child back z (Divide.pending back v n i j) k, Divide.edge back v n i,
    s.reg (if back then 24 else 8),s.reg (if back then 25 else 9),s.reg 12,s.reg 13,
    s.reg 26,s.reg (if back then 12 else 13)⟩


/-- The allocator builds the eastern triple first, then the western one.
The two original outer bounds are inherited from the parent. -/
def SpawnRows (h out : Heap) (a d : SiteData) (l r : ColumnRay.Shot) :=
  ∃ (x y z : Splitter.Mem) (v prev next : Loc) (i j k m n o : ℕ), x.heap = h ∧ z.heap = out ∧
    Divide.Built x y false d v prev i j k ∧ Divide.Built y z true a v next m n o ∧
    l = childShot y true a v next m n o ∧ r = childShot x false d v prev i j k

def Allocation (g out : Heap) (z : SiteData) (i : ℕ) (l r : ColumnRay.Shot) :=
  ∃ h a d p q u v, TieBookWrapper.Split h (a ∪ d) (g.erase z.addr) ∧ a.Disjoint d ∧
    SpawnRows h out (takeSite z i a p u) (dropSite z i d q v) l r

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
