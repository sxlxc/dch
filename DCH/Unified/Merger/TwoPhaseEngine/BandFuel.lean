module
public import DCH.Unified.Merger.TwoPhaseEngine.OutwardFuel
public import DCH.Unified.Merger.TwoPhaseEngine.StackOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Merger DisjointCore DisjointCoreTwoPhase Overlay PerturbCmp
open ArchiveWindow Fusion
open scoped Classical

variable {S T U : Finset Point} {H K : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S K tab)} {ys zs edit : List SiteData}
  {raw : List (SiteBand S T H)} {base h : TieBookWrapper.Heap} {w : Word}
  {mode : BandJob → HeldSegment S K tab → Prop} {rel : SiteBand S T H → SiteData → Prop}
  {τ : Params} {b : Bool} {W : EdgeWindows T U} {events : List (PhaseEvent T S K)}

def bandVolume (L : List Point) (raw : List (SiteBand S T H)) :=
  ((interiorBands raw).map (SiteBand.reverseColumns L)).sum

private theorem columns_le (L : List Point) (bs : List (SiteBand S T H)) :
    ((bs.filterMap reverseColumns).map fun u => openColumns L u.1 u.2).sum ≤
      (bs.map (SiteBand.reverseColumns L)).sum := by
  induction bs with
  | nil => exact le_rfl
  | cons band _ ih =>
    cases band with
    | ordinary => simpa [List.filterMap_cons,reverseColumns,SiteBand.reverseColumns] using ih
    | reversed a d =>
      cases a <;> cases d <;>
        simp only [List.filterMap_cons,reverseColumns,List.map_cons,List.sum_cons,SiteBand.reverseColumns]
      all_goals first | exact ih.trans (Nat.le_add_left ..) | exact Nat.add_le_add_left ih _

/-- Before any job is inspected, the packed stack already determines
the volume available to all outward shots, including descendant shots. -/
theorem band_allowance (stack : CoalescingStack mode base rel h w raw.reverse zs blocks.reverse)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) (L : List Point) :
    ((jobs blocks ys).map (Refine.allowance L)).sum ≤ bandVolume L raw := by
  have shape := stack.models.2
  simp only [List.reverse_reverse] at shape
  have eq : ((jobs blocks ys).map (Refine.allowance L)).reverse =
      ((blocks.map Seeding.columns).map fun u => openColumns L u.1 u.2) := by
    clear stack shape
    simp only [jobs,List.map_reverse,List.reverse_reverse]
    induction models with
    | nil => rfl
    | cons _ _ ih => rw [List.zipWith_cons_cons,List.map_cons,ih,List.map_cons,List.map_cons];rfl
  rw [←List.sum_reverse,eq,shape]
  exact columns_le _ _

theorem outward_le (stack : CoalescingStack mode base rel h w raw.reverse zs blocks.reverse)
    (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (forest : Refine.Forest W τ (jobs blocks ys) edit events) (L : List Point) :
    Refine.outward L events ≤ bandVolume L raw :=
  (forest.outward_le L).trans (band_allowance stack models L)

end DCH.Unified.Merger.TwoPhaseEngine.Second
