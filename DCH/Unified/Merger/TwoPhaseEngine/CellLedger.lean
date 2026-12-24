module
public import DCH.Unified.Merger.TwoPhaseEngine.CellDamage
public import DCH.Unified.Merger.DisjointCoreBack.Consumed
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


open DCH.Merger.Physical BridgeCode DisjointCore DisjointCoreBack
namespace CellTrace
variable {I J : Inputs} {old new : Finset Point} {L : List Point} {b : Bool}
  {p q : SiteEnd S T H} {s : PayloadState S} {F : List (StoredBand S T H)} {es : List (PhaseEvent S T H)} {d : Bool} {pivot : Point}

theorem selection_inside {events : List Ev} {z : Point}
    (selected : z ∈ PhaseEvent.selections events) :
    z ∈ S ∧ z ∈ interior (upperClosure T) := by
  obtain ⟨e,_,hit⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp selected)
  cases e with
  | inverted => cases hit
  | selected _ _ v c =>
    obtain rfl := Option.some.inj hit
    exact ⟨upperVertices_subset _ c.rays.vertex,interior_mono
      (show clippedRegion (upperClosure T) H ⊆ upperClosure T from inter_subset_left) c.inside⟩

/-- Exclude packet points before charging the two ledger sides. -/
theorem consumed (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (legal : LegalReplace I d pivot L) (edit : J = I.replace d pivot L)
    (source : S = (J.side b).toFinset) (target : T = (J.side (!b)).toFinset)
    (fresh : ∀ z ∈ upperVertices S, z.1 ∈ Ioo p.point.1 q.point.1 → z ∉ old)
    (kept : storedOrigins F ⊆ new) :
    consumedOrigins I J L old new b (PhaseEvent.selections es \ L.toFinset) := by
  obtain ⟨log,_,prod⟩ := run.events model
  intro z hz
  obtain ⟨sel,missing⟩ := Finset.mem_sdiff.mp hz
  have prior : z ∉ L := fun h => missing (List.mem_toFinset.mpr h)
  have chosen := kept (prod.kept sel)
  have unused : z ∉ old := by
    obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp sel)
    have pos := log.interior _ mem
    have real := log.realized _ mem
    cases e with
    | inverted => cases eq
    | selected _ _ v c =>
      have h : v.p = z := real.1.symm.trans (Option.some.inj eq)
      exact h ▸ fresh _ v.ray.vertex pos
  obtain ⟨alive,inside⟩ := selection_inside sel
  rw [source,List.mem_toFinset] at alive
  rw [target] at inside
  subst J
  have was : z ∈ I.side b := by
    cases d <;> cases b <;> first | exact alive | exact (splice_mem_source pivot L _ alive).resolve_right prior
  have shrink : upperClosure ((I.replace d pivot L).side (!b)).toFinset ⊆
      upperClosure (I.side (!b)).toFinset := by
    cases d <;> cases b <;> first | exact Subset.rfl | exact legal.shrinking
  refine ⟨prior,.inr ?_⟩
  simp only [departureCredit,phase,List.mem_toFinset,alive,inside,was,interior_mono shrink inside,
    chosen,unused,not_true_eq_false,↓reduceIte]
  decide

theorem exclude_packet {events : List Ev} {n : ℕ}
    (count : events.length ≤ (PhaseEvent.selections events).card + n) (L : List Point) :
    events.length ≤ (PhaseEvent.selections events \ L.toFinset).card + L.length + n := by
  have bound := Finset.card_le_card (show PhaseEvent.selections events ⊆
      (PhaseEvent.selections events \ L.toFinset) ∪ L.toFinset by
    intro z h
    by_cases m : z ∈ L.toFinset
    · exact Finset.mem_union_right _ m
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,m⟩))
  have size := bound.trans (Finset.card_union_le _ _)
  have := List.toFinset_card_le L
  omega

end CellTrace

end DCH.Unified.Merger.TwoPhaseEngine
