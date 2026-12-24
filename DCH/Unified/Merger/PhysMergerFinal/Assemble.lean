module

public import DCH.Unified.Merger.PhysMergerFinal.Resume
public import DCH.Unified.Bootstrap.Functor

/-! Lift a physical merger to the fully dynamic hull. Keep the bootstrap
dependencies here so that constructing the merger is independent of its clients. -/

@[expose] public section
namespace DCH.Unified

/-- The physical Join–Delete program, both bootstrap rounds and global rebuilding
use the same merger throughout. -/
theorem fullyDynamicHull_of_physMerger (M : PhysMerger) : HullProgram.ExistsWithBounds :=
  RoundWiring.fullyDynamicHull_of_unified M (Bootstrap.bootstrap M (JoinDelete.physJoinDelete M))

/-- The two spine edits suffice for all five public hull operations. -/
theorem fullyDynamicHull_of_spine (E : SpineEdits) : HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_physMerger E.physMerger

theorem fullyDynamicHull_of_repair (A : SpineRepair) : HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_spine (SpineEdits.ofEdit (width:=A.room) A.edit)

end DCH.Unified
