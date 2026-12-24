module
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedStack
public import DCH.Unified.Merger.TwoPhaseEngine.RecoveredCells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay Historical PhysMergerStep ArchiveWindow
open scoped Classical
variable {τ : Params} {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {scan : StageSource r I J K G b flip p xs f}
  {a : Slab τ scan} {raw : List (Bands τ scan)}
  {rows : CandidateTable ((painted τ J G).side b).toFinset}

/-- The reverse sweep supplies exactly the interior of the repaired interval.
The two possibly changed boundary sites are recorded in the resulting trace. -/
theorem HistoryStack.window (h : HistoryStack a raw)
    (core : Opposite (K:=scan.x.family τ (!b)) rows (interiorBands raw)) :
    ∃ credit, Nonempty (WindowResult a.view a.w.faces.part a.w.pair.back rows
      (scan.lo.eval τ) (scan.hi.eval τ) raw core.blocks (siteOrigins raw) credit core.energy
        (fun csp => 2*((8+csp)*a.view.fresh.length+417)) 4) := by
  let fr := a.fr
  let cuts := fun k m => (fr.cuts k m).shrink Set.Subset.rfl fr.shrink
  have model := RoofSite.on_domains fr.gp fr.dis cuts a.w.faces.domains
  have g := model.restrict a.w.faces.part.before.order a.w.faces.part.after.order
  let arr := ColumnArray.build _ (upperChain_increasing
    (discretize ((painted τ J G).side b).toFinset (scan.x.family τ b)))
  have ok (x : ℝ) : arr.Valid x := ColumnArray.valid_build (upperChain_increasing _) _
  have sub := clippedRegion_mono fr.shrink (scan.x.family τ b)
  obtain ⟨start,_⟩ := Updated.fresh a.w.faces.p arr g ⟨le_rfl,fr.width.le⟩ (ok _) sub
  obtain ⟨stop,_⟩ := Updated.fresh a.w.faces.q arr g ⟨fr.width.le,le_rfl⟩ (ok _) sub
  have pub := h.fragments.available g (storedRows _ rfl)
  obtain ⟨n,paid⟩ := archive_credit _ pub
  exact ⟨n,fr.window_rows model start stop pub (h.fragments.tiling g) paid core⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
