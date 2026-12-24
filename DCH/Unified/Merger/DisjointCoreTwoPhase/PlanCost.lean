module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PlanCandidates
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReversalBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open Historical Overlay PerturbCmp Filter
namespace ArchiveWindow
variable {S V T : Finset Point} {H D : Finset Shortcut} {w : ArchiveWindow S V T H D}

def Plan.traversal (p : w.Plan 125) :=
  let view := p.arr.splitSites w.part.live.cuts
  w.entryWork + (view.work + (view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum +
    SplitArray.potential view.last.keys.size + p.expenses.rounds + p.expenses.visits +
    p.expenses.rayWork + p.lookup + p.steps + SplitArray.potential p.last.keys.size + p.work)

def Plan.bank (p : w.Plan 125) := archivePotential S T p.forward.selected
  (p.reverse.selections.image PointCertificate.origin) p.forward.energy p.reverse.energy 125

def Plan.publication (p : w.Plan 125) :=
  Cleanup.retired.rate * p.patch.old.localPart.live.records.length + p.patch.window.live.records.length

/-- Reserve the full cost of visiting all raw headers, including fragments
erased before publication. Each multiplication uses the same archive plan. -/
theorem Plan.with_packing (p : w.Plan 125) (small : w.part.live.bands.length ≤ 32) :
    p.traversal + p.publication + (386*p.raw.length + 13) + 388*p.bank ≤
      388*w.oldPotential 125 + 511384*w.view.fresh.length + 4500000 := by
  have size := p.account.output_volume
  rw [← w.part.live.record_count,w.part.live.records_bands] at size
  have base : p.traversal + p.bank ≤ w.oldPotential 125 + (1318*w.view.fresh.length + 11184) := by
    simpa only [Plan.traversal, Plan.bank,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.one_mul] using p.balanced 0 0
  have next : p.traversal + p.publication + 2*p.bank ≤
      2*w.oldPotential 125 + 2*(1318*w.view.fresh.length + 11184) + 26*62 + 170 := by
    simpa only [Plan.traversal,Plan.publication,Plan.bank,Nat.one_mul,Nat.mul_one,Nat.add_assoc,
      show Cleanup.retired.rate = 62 from rfl] using p.balanced 62 1
  have ray : p.expenses.rayWork ≤ p.traversal := by unfold Plan.traversal;dsimp only;omega
  omega

end ArchiveWindow

private theorem price {t p v u e c : ℕ} (base : 14 ≤ p) (prod : p * 107 ≤ v)
    (large : 4096*(u+v) ≤ e) (room : e+t ≤ c) : t + p*78 + 4500000 ≤ c := by omega

theorem packing_allowance (L : List Point) :
    openingAllowance L + 511384*L.length + 4500000 ≤ C_tp*(1+L.length) := by
  have unit : 14 ≤ rate_sp := by
    have : 13 ≤ Shadow.cost := Nat.le_add_left ..
    have := shadow_room
    unfold rate_sp
    omega
  have tr : 107 ≤ treeRate := by have := treeRate_le;have := walk_room;omega
  have prod := Nat.mul_le_mul_left rate_sp tr
  have large : 4096 * (MergerReplace.unitPrice + rate_sp * treeRate) ≤ extra_core :=
    (MergerReplace.allowance _).property.trans (Nat.le_add_left ..)
  have room : extra_core + treeRate ≤ C_tp := by
    unfold C_tp Engine.fusionPrice Phase.pickPrice
    omega
  have step : treeRate + rate_sp*78 + 4500000 ≤ C_tp := price unit prod large room
  have pay := Nat.mul_le_mul_right (1+L.length) step
  rw [Nat.add_mul] at pay
  apply le_trans _ pay
  rw [Nat.mul_add 4500000,Nat.mul_one]
  unfold openingAllowance
  omega

theorem TwoPhaseInput.planned_budget {s d J G old xs I K side pivot L flip extra}
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    ∃ x root caller, x.lane = d.lane ∧ WindowPartition s d x root caller xs ∧
    ∀ᶠ τ in levels, ∃ (w : GeometricWindow τ I J K G side pivot L flip x xs)
        (p : w.model.Plan 125), w.opening = s.heap ∧
      p.traversal + p.publication + (386*p.raw.length + 13) + 388*p.bank +
        archiveReserve (d.exteriorSites false) + archiveReserve (d.exteriorSites true) +
        archiveReserve xs ≤ old + 388*w.model.oldPotential 125 + C_tp*(1+L.length) := by
  obtain ⟨x,root,caller,lane,layout,geo⟩ := input.geometry
  refine ⟨x,root,caller,lane,layout,?_⟩
  filter_upwards [geo] with τ win
  obtain ⟨w,eq⟩ := win
  obtain ⟨p⟩ := w.model.plan 125 le_rfl
  refine ⟨w,p,eq,?_⟩
  have pay := p.with_packing (w.aligned.length_eq.trans_le input.length)
  rw [w.fresh,List.length_map] at pay
  have len : (packet flip (!side) L).length = L.length := by simp [packet]
  rw [len] at pay
  have := packing_allowance L
  have := input.reserve_bound
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
