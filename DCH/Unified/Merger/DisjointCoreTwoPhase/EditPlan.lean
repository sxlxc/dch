module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchivePlan
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Events
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open DCH.Merger Historical Overlay Set PerturbCmp Filter DisjointCore DisjointCoreFront
open scoped Classical

/-- The edit and opening determine the logical events. A changed crossing
is in the ordered list exactly once and has an actual handle in this pass.
The work in this estimate is the historical archive work. -/
theorem TwoPhaseInput.edit_plan {s d J G old xs I K side pivot L flip extra}
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra)
    (edit : PerturbedEdit I K (!side) pivot L J G flip) :
    ∃ x root caller, x.lane = d.lane ∧ WindowPartition s d x root caller xs ∧
    ∀ᶠ τ in levels, ∃ (w : GeometricWindow τ I J K G side pivot L flip x xs)
        (plan : w.model.Plan 125) (points : List Point),
      points.Pairwise (fun a b => a.1 ≤ b.1) ∧ points.Nodup ∧
      (∀ p, p ∈ points ↔ p ∈ (painted τ J G).equalities \ (painted τ I K).equalities) ∧
      (∀ p ∈ points, ∃ e ∈ plan.raw.flatMap SiteBand.handles, e.point = p) ∧
      points.length ≤ 2*L.length+6 ∧
      (∀ moved : List Point, moved.length ≤ 6 → (points ++ moved).dedup.length ≤ 2*L.length+12) ∧
      let view := plan.arr.splitSites w.model.part.live.cuts
      let work := view.work + (view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum +
        SplitArray.potential view.last.keys.size + plan.expenses.rounds + plan.expenses.visits +
        plan.expenses.rayWork + plan.lookup + plan.steps + SplitArray.potential plan.last.keys.size +
        plan.work
      w.model.entryWork + work + archivePotential ((painted τ J G).side side).toFinset
        ((painted τ J G).side (!side)).toFinset plan.forward.selected
        (plan.reverse.selections.image PointCertificate.origin) plan.forward.energy plan.reverse.energy 125 ≤
        w.model.oldPotential 125 + 1318*L.length + 11184 := by
  obtain ⟨x,root,caller,lane,frame,plans⟩ := input.plan 125 le_rfl
  refine ⟨x,root,caller,lane,frame,?_⟩
  filter_upwards [plans,painted_events edit] with τ h bound
  obtain ⟨w,plan,len,handles⟩ := h
  obtain ⟨points,⟨sorted,nd,mem⟩,count,more⟩ := bound w.model.p.point.1 w.model.q.point.1
  refine ⟨w,plan,points,sorted,nd,fun p => (mem p).trans
    ⟨And.left,fun fresh => ⟨fresh,w.covers p fresh⟩⟩,
    fun p m => handles p ((mem p).mp m).1,count,more,?_⟩
  have pay := plan.balanced 0 0
  simp only [len,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.one_mul] at pay
  rw [Nat.add_assoc _ (1318 * L.length)]
  exact pay

end DCH.Unified.Merger.DisjointCoreTwoPhase
