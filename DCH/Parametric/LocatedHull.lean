module

public import DCH.JoinDelete.ExtractorPair
public import DCH.Parametric.PaperHull
public import DCH.Hull.ChartGrowthHull

/-! Both reductions applied to the merger with caller-selected names.
The native realization of a restricted call is not required for the
functional reductions, which quantify over all legal replacements. -/
@[expose] public section
noncomputable section
namespace DCH
open JoinDelete.Physical.ExtractorGate.Paper (public_spec)
open Primal.Physical

namespace Kinetic

theorem locatedHeap :
    ∃H : Type, ∃A : Instance H logBudget, Total A ∧
      (∀ {s v : Frame A} {op n}, (calls A).Tr s (op,n) v → Result s op v) ∧
      ∃ c : ℕ, (∀ s : Frame A, s.data.space A ≤ c*(s.lines.card+1)) ∧
        ∀ {v ops states}, CostedTrace (calls A) (Frame.empty A) ops v states →
          traceTime ops ≤ c*traceBudget budget states ops :=
  ⟨_,_,optimal_of_merger public_spec⟩

end Kinetic

namespace Parametric

theorem locatedHull : PaperHull.Guarantees (OptimalHull.heap public_spec) :=
  PaperHull.fromMerger public_spec

end Parametric

theorem fullyDynamicHull_of_located_editor {K : ℕ}
    (edits : ChartIndex.Growth.Epoch.OptimalEdits public_spec K) :
    HullProgram.ExistsWithBounds :=
  ChartIndex.Growth.of_updates public_spec edits

end DCH
