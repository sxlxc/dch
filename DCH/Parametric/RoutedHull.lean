module

public import DCH.JoinDelete.ExtractorRouteRun
public import DCH.Hull.ChartEpochSupport
public import DCH.Parametric.PaperHull
public import DCH.Hull.ChartGrowthHull

/-! The higher reductions with immediate initialization, two resident
books and caller-visible locators. The chart controller is the remaining
instruction-level premise. -/
@[expose] public section
noncomputable section
namespace DCH
open JoinDelete.Physical.ExtractorGate
open Primal.Physical

namespace Kinetic

theorem routedHeap :
    ∃H : Type, ∃A : Instance H logBudget, Total A ∧
      (∀ {s v : Frame A} {op n}, (calls A).Tr s (op,n) v → Result s op v) ∧
      ∃ c : ℕ, (∀ s : Frame A, s.data.space A ≤ c*(s.lines.card+1)) ∧
        ∀ {v ops states}, CostedTrace (calls A) (Frame.empty A) ops v states →
          traceTime ops ≤ c*traceBudget budget states ops :=
  ⟨_,_,optimal_of_merger Routed.spec⟩

end Kinetic

namespace Parametric

theorem routedHull : PaperHull.Guarantees (OptimalHull.heap Routed.spec) :=
  PaperHull.fromMerger Routed.spec

end Parametric

open ChartIndex.Growth.Epoch

theorem fullyDynamicHull_of_routed_controller {K : ℕ}
    (Q : Journal.Controller Routed.spec ((inner Routed.spec).heap base_mono) K)
    (primary : Q.Primary (Journal.firstIndex Routed.spec) (Parametric.boost_mono base_mono))
    (actions : Journal.Actions (Journal.firstIndex Routed.spec) (Parametric.boost_mono base_mono)
      Q.compiler Q.driver) : HullProgram.ExistsWithBounds :=
  ChartIndex.Growth.of_editor Routed.spec (Journal.Controller.editor primary actions)

end DCH
