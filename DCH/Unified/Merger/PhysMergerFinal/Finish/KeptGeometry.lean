module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RaisedGeometry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Conditions
import Mathlib.Tactic

/-! Surviving lines retain their endpoint tags, even after an endpoint disappears. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open DisjointCoreCreate
open Archive Incident
open Bridge
set_option maxRecDepth 4096


structure SurvivingGeometry (x : Data) (J : Inputs) (G : Finset Point) : Prop where
  tags : TaggedCuts x
  history : ∀ d, SpineFront.HistoricalTips x J G d
  facts : ∀ᶠ t in levels, ∀ d, CutFacts x (painted t J G) t d
  strict : ∀ᶠ t in levels, ∀ d, ∀ k ∈ x.family t d,
    StrictLocal k ((painted t J G).side (!d)).toFinset ((painted t J G).side d).toFinset

structure KeptGeometry (x : Data) (J : Inputs) (G : Finset Point) : Prop where
  tags : TaggedCuts x
  history : ∀ d, SpineFront.HistoricalTips x J G d
  facts : ∀ᶠ t in levels, GeometryAt x (painted t J G) t
  strict : ∀ᶠ t in levels, ∀ d, ∀ k ∈ x.family t d,
    StrictLocal k ((painted t J G).side (!d)).toFinset ((painted t J G).side d).toFinset

theorem SurvivingGeometry.complete {x J G} (s : SurvivingGeometry x J G)
    (dense : ∀ᶠ t in levels, SpacingAt t (painted t J G) x) : KeptGeometry x J G :=
  ⟨s.tags,s.history,(s.facts.and dense).mono fun _ ⟨c,h⟩ d => ⟨c d,h d⟩,s.strict⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
