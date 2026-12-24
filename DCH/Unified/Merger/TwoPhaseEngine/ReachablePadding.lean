module
public import DCH.Unified.Merger.TwoPhaseEngine.Padding
public import DCH.Unified.Merger.SpineFront.FirstCore

/-! The padding obstruction already occurs in the first deletion. Both chord
conditions follow from the concrete initializer, so there is no assumption
about the shortcuts of cores after arbitrary histories. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PerturbCmp PhysMergerStep Filter ColumnRay

theorem reachable_padding (p : Point) :
    ∃ D r u f s, ∃ (scan : deleted D r u p f s),
      (∀ᶠ τ in levels, Nonempty (Slab τ (ofScan scan))) ∧
      ∀ w l h q a, ¬ ColumnTree w l h scan.patch.rows q a := by
  obtain ⟨D,r,k,u,h,f,s,rep,fixed,sp,cur,root,dir,input⟩ := single_call_with_chords p
  obtain ⟨scan⟩ := reachable_scan_runs rep fixed (single_delete p) sp cur root dir input
  exact ⟨D,r,u,f,s,scan,slab_exists scan,no_patch_tree scan⟩

end DCH.Unified.Merger.TwoPhaseEngine
