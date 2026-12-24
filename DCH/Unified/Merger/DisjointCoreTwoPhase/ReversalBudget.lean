module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ExteriorFrame
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EditPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open Historical PerturbCmp Filter Dispatch DisjointCoreBack
open scoped Classical

private theorem absorb {p t c n r : ℕ} (large : 4096 * (p * t) ≤ r)
    (prod : p * 43 ≤ p * t) (base : 1 ≤ p) (room : r+t ≤ c) :
    (t + p * 78)*(1+n) + 640 + (1318*n+11184) ≤ c*(1+n) := by
  have step : t+p*78+11824 ≤ c := by omega
  have pay := Nat.mul_le_mul_right (1+n) step
  rw [Nat.add_mul] at pay
  apply le_trans _ pay
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [Nat.mul_add,Nat.mul_one,show 640 + (1318*n+11184) = 11824 + 1318*n by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n (by decide : 1318 ≤ 11824)) _

private theorem opening_price (L : List Point) :
    openingAllowance L + 640 + (1318*L.length+11184) ≤ C_tp * (1+L.length) := by
  have tr : 43 ≤ treeRate := by have := treeRate_le;omega
  have prod := Nat.mul_le_mul_left rate_sp tr
  have large : 4096 * (MergerReplace.unitPrice + rate_sp * treeRate) ≤ extra_core :=
    (MergerReplace.allowance _).property.trans (Nat.le_add_left ..)
  have room : extra_core + treeRate ≤ C_tp := by
    unfold C_tp Engine.fusionPrice Phase.pickPrice
    omega
  exact absorb ((Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans large) prod rate_sp_pos room

/-- Work, surviving storage and both selection potentials for one
fully exhausted worklist. The old archive pays for the deleted tree. -/
theorem TwoPhaseInput.reversal_budget {s : State} {d : WindowData} {J I : Inputs}
    {G K : Finset Point} {old extra : ℕ} {side flip b : Bool} {pivot : Point}
    {L : List Point} {z : SiteData}
    (input : TwoPhaseInput s d J G old [z] I K side pivot L flip extra)
    (edit : PerturbedEdit I K (!side) pivot L J G flip)
    (tag : action z = .walk b) (miss : Walk.target s z b = .nil) :
    ∃ t x root caller resident,
      (twoPhaseCoreRoutine side).Runs s t (siteReserve z + 640) (s.size + C_tp_space * (1+L.length)) ∧
      Hardware.Audited (twoPhaseCoreRoutine side) s t (siteReserve z + 640) s.size ∧
      (∀ i ∈ z.ids, i ∉ t.heap) ∧ Split t.heap d.directory (resident ∪ caller) ∧
      resident.Disjoint caller ∧ resident.keys = (exteriorIds x root d).toFinset ∧
      (∀ i ∈ resident, resident.lookup i = s.heap.lookup i) ∧
      (∀ y ∈ d.exteriorSites false ++ d.exteriorSites true, Clean resident y) ∧
      (∃ f, Nonempty (QueueInput (queueMem t) [] f f)) ∧
      ∀ᶠ τ in levels, ∃ (w : GeometricWindow τ I J K G side pivot L flip x [z])
        (plan : w.model.Plan 125),
        siteReserve z + 640 + archiveReserve (d.exteriorSites false) + archiveReserve (d.exteriorSites true) +
          archivePotential ((painted τ J G).side side).toFinset ((painted τ J G).side (!side)).toFinset
            plan.forward.selected (plan.reverse.selections.image PointCertificate.origin)
            plan.forward.energy plan.reverse.energy 125 ≤
        old + w.model.oldPotential 125 + C_tp * (1+L.length) := by
  obtain ⟨t,run,audit,gone,read,f,_,queue⟩ := twoPhaseCoreRoutine_runs_reversal input tag miss
  obtain ⟨x,root,caller,_,layout,geo⟩ := input.edit_plan edit
  obtain ⟨res,split,sep,keys,keep,clean⟩ := layout.after_release (t:=t)
    (by simpa using gone) (by simpa using read)
  refine ⟨t,x,root,caller,res,run.mono le_rfl (Nat.le_add_right ..),audit,gone,split,sep,keys,
    keep,clean,⟨f,queue⟩,?_⟩
  filter_upwards [geo] with τ info
  obtain ⟨w,plan,_,_,_,_,_,_,_,pay⟩ := info
  refine ⟨w,plan,?_⟩
  have bound := input.reserve_bound
  simp only [archiveReserve,List.map_singleton,List.sum_singleton] at bound ⊢
  have := opening_price L
  dsimp only at pay
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
