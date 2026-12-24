module
public import DCH.Unified.Merger.TwoPhaseEngine.TraceCharge
public import DCH.Merger.ReverseColumnBudget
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

/-- Materializing a clipped stationary roof is paid from the decrease
in the selection-independent column potential, plus a packet allowance. -/
theorem roof_charge (a : Slab τ scan) (plan : a.window.Plan 125) :
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let roof := UpperChain (discretize S (scan.x.family τ (!b)))
    ((interiorBands plan.raw).map (SiteBand.reverseColumns roof)).sum + columnPotential S T ≤
      columnPotential S V + 3*xs.length + 180 := by
  intro S V T roof
  have fr := a.fr
  have model := RoofSite.on_domains fr.gp fr.dis
    (fun k m => (fr.cuts k m).shrink Set.Subset.rfl fr.shrink) fr.domain
  have tile := (SiteBand.fuse_correct plan.tiling model).tiling
  have sub : (interiorBands plan.raw).Sublist (SiteBand.fuse plan.raw) := List.filter_sublist
  have short : a.window.part.live.cuts.length ≤ 26 := by
    rw [←a.window.part.live.record_count,a.window.part.live.records_bands]
    exact a.aligned.length_eq.trans_le (a.small.trans (by decide))
  have paid := fr.column_budget tile sub short
  rw [a.fresh] at paid
  simpa only [packet,List.length_map] using paid

theorem trace_budget (a : Slab τ scan) (plan : a.window.Plan 125) :
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    plan.steps + plan.core.energy + 2*columnPotential S T ≤
      2*columnPotential S V + 50*xs.length + 448 + 19*plan.raw.length := by
  have sub : (interiorBands plan.raw).Sublist (SiteBand.fuse plan.raw) := List.filter_sublist
  have len := sub.length_le.trans (SiteBand.fuse_length plan.raw)
  have roof := roof_charge a plan
  obtain ⟨pay,vol⟩ := trace_charge a plan
  dsimp only at roof pay vol ⊢
  omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
