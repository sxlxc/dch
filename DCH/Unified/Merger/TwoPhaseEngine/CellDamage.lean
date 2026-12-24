module
public import DCH.Unified.Merger.TwoPhaseEngine.CellCount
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

theorem old_size {V : Finset Point} {G : Finset Shortcut} (bs : List (SiteBand S V G)) :
    (bs.flatMap SiteBand.handles).length ≤ 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have small : b.handles.length ≤ 2 := by
      cases b with
      | reversed a d => cases a <;> cases d <;> simp [SiteBand.handles,ReverseEnd.handles]
      | ordinary b =>
        cases b with
        | normal a d => cases a <;> cases d <;> simp [SiteBand.handles,Band.endpoints]
        | inverted => exact le_rfl
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- A surviving old contact is covered by the historical guard list.
Every other left contact is charged to the splice damage bound. -/
theorem split_bound {p q : End} {s F es} (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    {V : Finset Point} {G : Finset Shortcut} {view : SpliceView} (edit : view.Valid V T)
    (gp : GeneralPosition (T ∪ S : Finset Point)) (dis : Disjoint T S)
    (bs : List (SiteBand S V G)) (small : bs.length ≤ 24)
    (prior : ∀ u : Point, u.1 ∈ Icc p.point.1 q.point.1 → u ∈ upperHull S →
      u ∈ upperHull V → ∃ e ∈ bs.flatMap SiteBand.handles, e.point = u)
    {old : Finset Point}
    (free : ∀ z ∈ upperVertices S, z.1 ∈ Ioo p.point.1 q.point.1 → z ∉ old) :
    PhaseEvent.selections es ⊆ storedOrigins F \ old ∧
    es.length ≤ (PhaseEvent.selections es).card + 2*view.fresh.length + 54 := by
  obtain ⟨log,_,prod⟩ := run.events model
  obtain ⟨fresh,eq,bound⟩ := edit.new_equalities_bound gp dis
  let before := ((bs.flatMap SiteBand.handles).map EdgeEquality.point).toFinset
  have size : before.card ≤ 2*bs.length :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact old_size bs)
  have cost := run.count model cuts (D:=before ∪ fresh) (by
    intro u col hs ht
    by_cases was : u ∈ upperHull V
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr (prior u col hs was)))
    apply Finset.mem_union_right
    change u ∈ (fresh : Set Point)
    rw [eq]
    exact ⟨⟨ht,hs⟩,was⟩)
  refine ⟨?_,by have := Finset.card_union_le before fresh; omega⟩
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨prod.kept hz,?_⟩
  obtain ⟨event,mem,choice⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hz)
  have pos := log.interior _ mem
  have real := log.realized _ mem
  cases event with
  | inverted => cases choice
  | selected _ _ v c =>
    have point : v.p = z := real.1.symm.trans (Option.some.inj choice)
    exact point ▸ free _ v.ray.vertex pos

end CellTrace

end DCH.Unified.Merger.TwoPhaseEngine
