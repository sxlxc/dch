module
public import DCH.Unified.Merger.TwoPhaseEngine.BandFuel
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedStack
public import DCH.Unified.Merger.TwoPhaseEngine.PacketEvents
public import DCH.Merger.ReverseColumnBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open MergerBands ColumnRay Fusion CertRefine TaggedLane ArchiveWindow
open scoped Classical

/-- The fused tiling counts each column at most once, including when
the raw stack contains several consecutive reverse fragments. -/
theorem Repaired.bandVolume_le {S T : Finset Point} {H : Finset Shortcut}
    {raw : List (SiteBand S T H)} (d : Repaired raw) {n : ℕ} (p : d.Packet n) (L : List Point) :
    bandVolume L raw ≤ L.length := by
  have sub : (interiorBands raw).Sublist (SiteBand.fuse raw) := List.filter_sublist
  apply ((sub.map (SiteBand.reverseColumns L)).sum_le_sum (fun _ _ => Nat.zero_le _)).trans
  have tile := d.complete.1
  rw [p.1] at tile
  rw [Tiling_columns tile, List.countP_eq_length_filter]
  exact List.length_filter_le ..

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f} {a : Slab τ scan} {raw : List (Bands τ scan)}

/-- The physical history suffices for the same reserve bound as a window plan. -/
theorem HistoryStack.roof_charge (h : HistoryStack a raw) :
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let roof := UpperChain (discretize S (scan.x.family τ (!b)))
    bandVolume roof raw + columnPotential S T ≤ columnPotential S V + 3*xs.length + 180 := by
  have short : a.w.faces.part.live.cuts.length ≤ 26 := by
    rw [←a.w.faces.part.live.record_count,a.w.faces.part.live.records_bands]
    exact a.aligned.length_eq.trans_le (a.small.trans (by decide))
  have sub : (interiorBands raw).Sublist (SiteBand.fuse raw) := List.filter_sublist
  have paid := a.fr.column_budget h.repaired.complete.1 sub short
  rw [a.fresh] at paid
  simpa only [bandVolume,DisjointCoreFront.packet,List.length_map] using paid

end DCH.Unified.Merger.TwoPhaseEngine.Second
