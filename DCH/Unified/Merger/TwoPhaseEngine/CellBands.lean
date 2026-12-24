module
public import DCH.Unified.Merger.TwoPhaseEngine.CellArchive
public import DCH.Merger.MergeReverseBands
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

/-- The whole-job constructor of the physical stack takes two equality
ends even when the streak arose inside a single stationary cell. -/
def bands (F : List (StoredBand S T H)) :=
  ((F.map StoredBand.band).map SiteBand.ordinary).map SiteBand.normalize

theorem normalized (F : List (StoredBand S T H)) :
    (bands F).flatMap SiteBand.handles =
      ((F.map StoredBand.band).map SiteBand.ordinary).flatMap SiteBand.handles ∧
    siteOrigins (bands F) = storedOrigins F ∧
    SiteBand.fuse (bands F) = bands F := by
  induction F with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨handles,names,fused⟩ := ih
    change _ ∧ siteOrigins ([_] ++ bands bs) = _ ∧ _
    rw [siteOrigins_append,names]
    have fold : SiteBand.fuse (bands (b::bs)) =
        SiteBand.put (SiteBand.ordinary b.band).normalize.normalize (bands bs) := by
      change SiteBand.put _ (SiteBand.fuse (bands bs)) = _
      rw [fused]
    rw [fold]
    cases b <;>
      simp only [bands,List.map_cons,List.flatMap_cons,StoredBand.band,
         SiteBand.normalize] at handles ⊢ <;>
      rw [handles] <;>
      simp [siteOrigins,storedOrigins,SiteBand.names,StoredBand.names,SiteBand.handles,
        Band.endpoints,ReverseEnd.handles,SiteBand.put]

theorem stack_tiling {p q : End} {s F es} (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1) :
    SiteBand.Tiling U p.point.1 q.point.1 (bands F) := by
  suffices ∀ {l r} {bs : List (SiteBand S T H)}, SiteBand.Tiling U l r bs →
      SiteBand.Tiling U l r (bs.map SiteBand.normalize) from this (run.tiling model)
  intro l r bs tile
  induction tile with
  | nil => exact .nil _
  | cons b sound width _ ih =>
    obtain ⟨valid,lo,hi,_⟩ := b.normalize_ok sound
    rw [List.map_cons,← lo]
    exact .cons _ valid (by rw [lo,hi];exact width) (by rw [hi];exact ih)

end CellTrace

end DCH.Unified.Merger.TwoPhaseEngine
