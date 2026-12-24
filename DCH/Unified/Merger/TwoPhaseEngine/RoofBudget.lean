module
public import DCH.Unified.Merger.TwoPhaseEngine.RoofPass
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open MergerBands ColumnRay Fusion CertRefine TaggedLane ArchiveWindow

namespace Second

theorem roof_budget (a : Slab τ scan) (plan : a.window.Plan 125) {ys : List SiteData}
    (models : plan.core.blocks.Forall₂ (CandidateModels (!b) τ) ys) :
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    ∃ time, RoofPass τ b S (scan.x.family τ (!b)) (storedRows (UpperChain T) rfl)
      a.window.back plan.core.blocks ys plan.last plan.lookup time ∧
      time + plan.lookup + 18*columnPotential S T + 13192*plan.bank ≤
        18*columnPotential S V + 13192*a.window.oldPotential 125 + 153003240*(1+xs.length) := by
  obtain ⟨time,pass,paid⟩ := roof_pass plan.trace models
  have cols := roof_charge a plan
  have num := blocks_bound a plan
  have budget := plan.with_packing (a.aligned.length_eq.trans_le (a.small.trans (by decide)))
  have len : a.window.view.fresh.length = xs.length := by
    change a.view.fresh.length = _
    rw [a.fresh];simp [packet]
  rw [len] at budget
  have sub : plan.lookup + plan.steps ≤ plan.traversal := by unfold Plan.traversal;dsimp only;omega
  dsimp only at cols ⊢
  exact ⟨time,pass,by omega⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine
