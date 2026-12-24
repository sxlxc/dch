module

public import DCH.Unified.Merger.Theorem
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Hull

@[expose] public section
namespace DCH

/-- Paper Theorem 1. The physical merger supplies Join–Delete and both
bootstrap rounds of the fully dynamic hull construction. -/
theorem fullyDynamicHull : HullProgram.ExistsWithBounds := by
  obtain ⟨merger⟩ := Merger.existsWithBounds
  exact Unified.fullyDynamicHull_of_physMerger merger

end DCH
