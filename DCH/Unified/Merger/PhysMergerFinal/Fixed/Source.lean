module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Target
public import DCH.Unified.Merger.PhysMergerFinal.SeekAt
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Live
import Mathlib.Tactic

/-! A post-trim row has either been skipped in the reverse direction
or carries a crossing or a surviving stationary ray on each side. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value low high : Word}


namespace Fixed

def Source (a : Enclosed w t) (g : Heap) (y : SiteData) :=
  (Seek.Matches b y ↔ y.polarity = !b) ∧
  (y ∈ stream true w.hist → y.polarity = b ∧ CutList.ClosedSite w.x g y) ∧
  (y.polarity = !b → Launch.StampedAt a g y ∧ ∀ back,
    (boundary y back).kind = .equality ∨ ∃ z ∈ stream false w.hist,
      boundary y back = boundary z back ∧ Refresh.Clear w z back)

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
