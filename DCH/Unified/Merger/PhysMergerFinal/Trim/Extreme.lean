module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedSite
import Mathlib.Tactic

/-! One logical witness suffices for all guard tests on a closed splitter.
Choose the largest admissible red prefix when cutting the right side and
the largest blue suffix when cutting the left. This choice never enters the
machine code. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open SplitterFast (fastSplitter Wrapped JoinedRep)
open scoped Classical

variable {z : SiteData} {c d : ProtectedColoring z.entries.length} {back : Bool}

def rank {n : ℕ} (back : Bool) (c : ProtectedColoring n) :=
  if back then n - c.redEnd.val else c.beforeBlue.val

def Extreme (z : SiteData) (back : Bool) (c : ProtectedColoring z.entries.length) :=
  ∀ d, fastSplitter.closed z.handle z.entries d z.splitterPhi z.storage →
    rank back c ≤ rank back d

theorem tree_of_closed (suspended : Opening.Retained z)
    (old : fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage) :
    Joined.Tree z.handle z.entries c z.splitterPhi z.storage := by
  change SplitterFast.closed .. at old
  rcases old with ⟨nil,_⟩|⟨_,tree⟩
  · obtain ⟨_,_,_,_,⟨_,addr,_⟩,_⟩ := suspended
    rw [nil] at addr;contradiction
  exact tree

theorem extreme (back : Bool) (suspended : Opening.Retained z) :
    ∃ c, Joined.Tree z.handle z.entries c z.splitterPhi z.storage ∧
      Extreme z back c := by
  let P := fun n => ∃ c, Joined.Tree z.handle z.entries c z.splitterPhi z.storage ∧
    rank back c = n
  have ex : ∃ n, P n := by
    obtain ⟨j,c,wrap⟩ := suspended
    exact ⟨_,c,⟨j,wrap⟩,rfl⟩
  obtain ⟨c,wrap,eq⟩ := Nat.find_spec ex
  refine ⟨c,wrap,fun d old => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨d,tree_of_closed suspended old,rfl⟩

theorem Extreme.transfer (outer : Extreme z back c)
    (old : fastSplitter.closed z.handle z.entries d z.splitterPhi z.storage)
    {n : ℕ} (bound : Joined.Guards back c n) : Joined.Guards back d n := by
  have le := outer d old
  have lim := c.redEnd.isLt
  have lim' := d.redEnd.isLt
  cases back <;> simp only [rank,Joined.Guards,Bool.false_eq_true,↓reduceIte] at * <;> omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
