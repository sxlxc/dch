module
public import DCH.Unified.Merger.TwoPhaseEngine.OpeningCursors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp Overlay Filter PhysMergerStep HeapFrame ColumnRay MergerBands

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}

/-- The heap emitted by the ordered opening contains a stationary site
whose two cursor fields are null on the entire tail of levels. -/
theorem front_ordered_missing_cursors
    (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
      a lo hi rows l right vs)
    (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) :
    let patch := (frontSource post).patch
    ∃ (v : Opening.Mem) (y z : State), ∃ hist k site,
      (orderedPatch b).Runs (frontSweep t patch.west patch.east)
        (Banks.store (Banks.store v.reg y.reg y.heap).reg z.reg z.heap) k
        (t.size + ColumnRay.C_col_space*(3+xs.length)) ∧
      site ∈ stream false hist ∧
      field z.heap site.addr 7 = .nil ∧ field z.heap site.addr 8 = .nil := by
  intro patch
  obtain ⟨v,y,z,hist,k,run,⟨site,mem⟩,vacant⟩ := front_stationary_cursor_gap post change legal
  exact ⟨v,y,z,hist,k,site,run,mem,vacant site mem⟩

end DCH.Unified.Merger.TwoPhaseEngine
