module
public import DCH.Unified.Merger.TwoPhaseEngine.CellTrace
public import DCH.Merger.InitialCertificate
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

theorem CellTrace.certificate {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : CellTrace w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    Band.Tiles p.point.1 q.point.1 (bands.map StoredBand.band) ∧
    ∀ b ∈ bands, b.Valid ∧ b.band.Sound U := by
  induction run with
  | zero same => exact ⟨same,by simp⟩
  | pause f later covered ord rows =>
    have gap := SiteEnd.covered_gap _ _ ord (rows.search_covered f.bits covered)
    refine ⟨⟨rfl,ord.1,rfl⟩,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨⟨rows,ord,f.bits,covered⟩,gap,fun _ hx => model.normal_polarity gap.some hx⟩
  | select f a c eq l r _ _ il ir =>
    have ⟨tl,sl⟩ := il (model.restrict le_rfl r.1.le)
    have ⟨tr,sr⟩ := ir (model.restrict l.1.le le_rfl)
    exact ⟨List.map_append .. ▸ tl.append tr,fun b hb => (List.mem_append.mp hb).elim (sl b) (sr b)⟩
  | invert f a e g hit _ _ il ir =>
    have mid := hit.left.2.trans hit.right.1
    have ⟨tl,sl⟩ := il (model.restrict le_rfl (mid.trans_le hit.right.2).le)
    have ⟨tr,sr⟩ := ir (model.restrict (hit.left.1.trans_lt mid).le le_rfl)
    refine ⟨?_,?_⟩
    · rw [List.map_append,List.map_cons]
      exact tl.append ⟨rfl,mid,tr⟩
    · intro b hb
      rcases List.mem_append.mp hb with h|h
      · exact sl _ h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨trivial,hit.polarity⟩
      · exact sr _ h

theorem CellTrace.tiling {w : EdgeWindows S U} {p q : End} {s bs work} (run : CellTrace w p q s bs work)
    (model : RoofSite S T U H p.point.1 q.point.1) :
    SiteBand.Tiling U p.point.1 q.point.1 ((bs.map StoredBand.band).map SiteBand.ordinary) := by
  obtain ⟨tile,geom⟩ := run.certificate model
  apply SiteBand.Tiling.fromPhase tile
  rintro b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  exact (geom _ hz).2


theorem CellTrace.crossings {p q : End} {s bands es} (run : CellTrace W p q s bands es)
    (model : RoofSite S T U H p.point.1 q.point.1) (width : p.point.1 < q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (spans : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {u : Point} (col : u.1 ∈ Icc p.point.1 q.point.1) :
    (∃ e ∈ ((bands.map StoredBand.band).map SiteBand.ordinary).flatMap SiteBand.handles,
      e.point = u) ↔ u ∈ upperHull S ∧ u ∈ upperHull T :=
  (run.tiling model).exact_equalities model width cuts gp dis spans col

end DCH.Unified.Merger.TwoPhaseEngine
