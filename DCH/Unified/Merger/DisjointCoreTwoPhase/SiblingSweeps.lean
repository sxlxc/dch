module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.InheritedRay
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SweptColumns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
open DCH.Merger DisjointCore DisjointCoreFront PerturbCmp SymbolicApply
open DisjointCoreTwoPhase.Scan DisjointCoreCreate.Anchors
open scoped Classical

variable {x : Data} {side : Bool} {pre mid post : List Loc} {u v : Loc}
    {τ : Params} {S : Finset Point}

/-- The directional premise of swept_visited cannot hold on both full
child slices. The backward scan starts at the larger column. -/
theorem sibling_directions (chain : ChainAt (x.lane side) τ S)
    (eq : x.lane side = pre ++ u :: (mid ++ v :: post)) (origin : Point) :
    ¬ ((∀ y ∈ mid ++ [v], ahead true origin (y.eval τ)) ∧
       (∀ y ∈ u :: mid, ahead false origin (y.eval τ))) := by
  rintro ⟨left,right⟩
  have ord := upperChain_increasing S
  rw [← chain.order,List.pairwise_map,eq,List.pairwise_append] at ord
  have lt := (List.pairwise_cons.mp ord.2.1).1 v (by simp)
  exact lt.not_ge (le_trans (left v (by simp)) (right u List.mem_cons_self))

/-- The exact charge for one child includes one retained guard. -/
theorem inherited_charge (x : Data) (side back : Bool) (u v : Loc) (mid : List Loc)
    (ray : SymShortcut) :
    let tests := inheritedTests x side back u v mid
    (swept ray tests).length + ((rest ray tests).length + 1) = mid.length + 2 := by
  intro tests
  rw [← Nat.add_assoc,← List.length_append,split_tests]
  cases back <;> simp [tests,inheritedTests,points]

/-- A second split duplicates the current interval before either ray
runs. The two remaining widths and the tests account for both copies. -/
theorem sibling_charge (x : Data) (side : Bool) (u v : Loc) (mid : List Loc)
    (left right : SymShortcut) :
    let ls := inheritedTests x side true u v mid
    let rs := inheritedTests x side false u v mid
    (swept left ls).length + (swept right rs).length +
      ((rest left ls).length + 1) + ((rest right rs).length + 1) = 2 * (mid.length + 2) := by
  have := inherited_charge x side true u v mid left
  have := inherited_charge x side false u v mid right
  dsimp only at *
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
