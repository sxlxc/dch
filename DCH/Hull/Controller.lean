module

public import DCH.Hull.ChartGrowthHull
public import DCH.Parametric.PaperHull
public import DCH.Hull.ChartEpochSupport

@[expose] public section
namespace DCH

open Primal.Physical
open Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search

open ChartIndex.Growth.Epoch

/-- The point registry, dispatcher and both rebuilding loops are supplied
by the reduction. The two premises concern the block updates and the
individual journal commands of the same fixed controller. -/
theorem fullyDynamicHull_of_controller {K : ℕ}
    (Q : Journal.Controller specification ((inner specification).heap base_mono) K)
    (primary : Q.Primary (Journal.firstIndex specification) (Parametric.boost_mono base_mono))
    (actions : Journal.Actions (Journal.firstIndex specification) (Parametric.boost_mono base_mono)
      Q.compiler Q.driver) : HullProgram.ExistsWithBounds :=
  ChartIndex.Growth.of_editor specification (Journal.Controller.editor primary actions)

end DCH
