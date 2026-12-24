module
public import DCH.Unified.Merger.TwoPhaseEngine.CellEvents
public import DCH.Merger.SelectionRetention
public import DCH.Merger.NewEqualities
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


namespace CellTrace

/-- A selection owns its vertex. A reversal owns its left crossing. -/
def charge : Ev → Point ⊕ Point
  | .selected _ _ _ c => .inl c.origin
  | .inverted _ _ _ e _ => .inr e.point

variable {es : List (PhaseEvent S T H)} {p q : SiteEnd S T H}

theorem log_distinct {l r : ℝ} (log : DispatchLog W l r es) : (es.map charge).Nodup := by
  apply List.pairwise_map.mpr
  apply (log.apart.and log.pivots).imp_of_mem
  intro a b ma mb pair eq
  have ra := log.realized a ma
  have rb := log.realized b mb
  cases a <;> cases b <;> simp only [charge,Sum.inl.injEq,Sum.inr.injEq] at eq
  · exact pair.2.ne (congrArg Prod.fst (ra.1.symm.trans (eq.trans rb.1)))
  · contradiction
  · contradiction
  exact (ra.left.2.trans ra.right.1).not_ge (pair.1.trans_eq (congrArg Prod.fst eq.symm))

theorem distinct (log : EventList W p q es) : (es.map charge).Nodup := log_distinct log.dispatchLog

variable {s : PayloadState S} {F : List (StoredBand S T H)}

/-- The old cell can have selected vertices only at its ends. The new
endpoints need not use the same clipping certificates. -/
theorem retains (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1) (width : p.point.1 < q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    {z : Point} (vertex : z ∈ upperVertices S) (inside : z ∈ interior (upperClosure T))
    (edge : z.1 = p.point.1 ∨ z.1 = q.point.1) : z ∈ storedOrigins F := by
  rw [← packed_origins]
  apply boundary_origin (run.tiling model) width vertex _ edge
  rw [model.clipped]
  exact (clipped_classification cuts vertex.1).2.mpr inside

theorem log_count {l r : ℝ} (log : DispatchLog W l r es)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    {D : Finset Point} (cap : ∀ u : Point, u.1 ∈ Icc l r →
      u ∈ upperHull S → u ∈ upperHull T → u ∈ D) :
    es.length ≤ (PhaseEvent.selections es).card + D.card := by
  have sub : (es.map charge).toFinset ⊆ (PhaseEvent.selections es).disjSum D := by
    intro z h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have real := log.realized a ha
    cases a with
    | selected l r v c =>
      exact Finset.inl_mem_disjSum.mpr (List.mem_toFinset.mpr
        (List.mem_filterMap.mpr ⟨_,ha,rfl⟩))
    | inverted l r v e g =>
      have near := log.extent _ ha
      exact Finset.inr_mem_disjSum.mpr (cap e.point
        ⟨near.1,real.left.2.le.trans (log.inside _ ha).2.le⟩
        e.front ((front_unchanged cuts e.inner).mp e.facing))
  simpa only [Finset.card_disjSum,List.toFinset_card_of_nodup (log_distinct log),List.length_map]
    using Finset.card_le_card sub

theorem count (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    {D : Finset Point}
    (cap : ∀ u : Point, u.1 ∈ Icc p.point.1 q.point.1 →
      u ∈ upperHull S → u ∈ upperHull T → u ∈ D) :
    es.length ≤ (PhaseEvent.selections es).card + D.card := by
  exact log_count (run.events model).1.dispatchLog cuts cap

end CellTrace

end DCH.Unified.Merger.TwoPhaseEngine
