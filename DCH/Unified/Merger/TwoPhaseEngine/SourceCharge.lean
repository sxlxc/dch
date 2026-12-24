module
public import DCH.Unified.Merger.TwoPhaseEngine.CoalesceWindows
public import DCH.Merger.SpliceSecondPaid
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

theorem volume_bound (a : Slab τ scan) (plan : a.window.Plan 125) :
    reverseSize ((painted τ J G).side b).toFinset (interiorBands plan.raw) ≤ xs.length + 2 := by
  have fr := a.fr
  have model := RoofSite.on_domains fr.gp fr.dis
    (fun k m => (fr.cuts k m).shrink Set.Subset.rfl fr.shrink) fr.domain
  have tile := (SiteBand.fuse_correct plan.tiling model).tiling
  have wings := Sites.choice_wings a.w.faces.part fr.left fr.right fr.first fr.last
  have whole := reversed_packet tile fr.edit fr.left fr.right wings
    (fun _ m => span_between (endpoint_mem a.w.faces.p) (endpoint_mem a.w.faces.q) m)
  have sub : (interiorBands plan.raw).Sublist (SiteBand.fuse plan.raw) := List.filter_sublist
  refine le_trans ((sub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)) (whole.trans ?_)
  change a.view.fresh.length + 2 ≤ _
  rw [a.fresh];simp [packet]

theorem blocks_bound (a : Slab τ scan) (plan : a.window.Plan 125) :
    plan.core.blocks.length ≤ plan.raw.length := by
  have sub : (interiorBands plan.raw).Sublist (SiteBand.fuse plan.raw) := List.filter_sublist
  exact ((Nat.le_add_left ..).trans_eq (opposite_count plan.core)).trans
    (sub.length_le.trans (SiteBand.fuse_length plan.raw))


def extraRate := treeRate + bandRate + 97

/-- Include every visit to a source tree and its entire release in the
price of the same archive plan that supplies the fused bands. -/
theorem source_charge (a : Slab τ scan) (plan : a.window.Plan 125) :
    let bs := interiorBands plan.raw
    let n := plan.core.blocks.length
    let volume := reverseSize ((painted τ J G).side b).toFinset bs
    candidateSpace bs n + C_col_space*(1+volume) ≤ 10*(1+xs.length+n) ∧
    plan.traversal + plan.publication + (386*plan.raw.length + candidateCost bs n +
      22*n + bandRate*(n+volume) + 17) + 388*(1+extraRate)*plan.bank ≤
      388*(1+extraRate)*a.window.oldPotential 125 +
        (4500004*(1+extraRate))*(1+xs.length) := by
  intro bs n volume
  have vol : volume ≤ xs.length+2 := volume_bound a plan
  have num : n ≤ plan.raw.length := blocks_bound a plan
  have sp : candidateSpace bs n = 2*volume + 3*n := rfl
  constructor
  · rw [sp,C_col_space];omega
  have base := plan.with_packing (a.aligned.length_eq.trans_le (a.small.trans (by decide)))
  have sz : a.window.view.fresh.length = xs.length := by
    change a.view.fresh.length = _
    rw [a.fresh];simp [packet]
  rw [sz] at base
  have mult := Nat.mul_le_mul_left extraRate base
  have lift := Nat.mul_le_mul_left extraRate
    (show n+volume ≤ plan.raw.length+(xs.length+2) by omega)
  have charge : candidateCost bs n + 22*n + bandRate*(n+volume) ≤ extraRate*(n+volume) := by
    change (treeRate+17)*(n+volume) + 58*n + _ + _ ≤ _
    unfold extraRate
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm extraRate 386,Nat.mul_left_comm extraRate 388,
    Nat.mul_left_comm extraRate 511384,Nat.mul_comm extraRate 4500000,
    Nat.mul_assoc] at mult lift charge ⊢
  omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
