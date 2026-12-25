module

public import DCH.Opaque.Compile
public import DCH.Unified.Merger.Theorem
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Hull

@[expose] public section
namespace DCH

/-- The virtual program. The physical merger supplies Join–Delete and both
bootstrap rounds of the fully dynamic hull construction. -/
theorem virtualFullyDynamicHull : HullProgram.ExistsWithBounds := by
  obtain ⟨merger⟩ := Merger.existsWithBounds
  exact Unified.fullyDynamicHull_of_physMerger merger

/-- Paper Theorem 1. One fixed program works for all legal histories and
all choices of fresh physical addresses, including arbitrary reuse. -/
theorem fullyDynamicHull : HullProgram.OpaqueExistsWithBounds :=
  Opaque.compile virtualFullyDynamicHull

end DCH
