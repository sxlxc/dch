module
public import DCH.Unified.Merger.SpineBack.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CoreClosure
open PointerMachine DisjointCore
open TieBookWrapper (Heap)
open scoped Classical

/-- Retained rows reuse the old placement through lookup equalities.
Changed and fresh vertices supply the new incident, locator and cache rows. -/
theorem placement_of_local_update {old y : Data} {oldTab tab : IncidentTable}
    {oldBase oldPlaced g placed : Heap} {retained : Finset Loc}
    (prior : Placement oldBase oldPlaced old.all.toFinset oldTab)
    (keys : placed.keys = g.keys ∪ incidentIds y.all.toFinset tab)
    (inj : Set.InjOn (fun v => (tab v).addr) (↑y.all.toFinset : Set Loc))
    (keep : ∀ v ∈ y.all, v ∈ retained →
      v ∈ old.all ∧ tab v = oldTab v ∧
      g.lookup (tab v).addr = oldBase.lookup (tab v).addr ∧
      g.lookup v.addr = oldBase.lookup v.addr ∧
      placed.lookup (tab v).addr = oldPlaced.lookup (tab v).addr ∧
      placed.lookup v.addr = oldPlaced.lookup v.addr ∧
      placed.lookup v.cache = oldPlaced.lookup v.cache)
    (updated : ∀ v ∈ y.all, v ∉ retained →
      (tab v).addr ∉ g ∧ placed.lookup (tab v).addr = some (incidentRow (tab v)) ∧
      (∀ r, g.lookup v.addr = some r → placed.lookup v.addr = some (pinned r (tab v))) ∧
      placed.lookup v.cache = some (cached v))
    (other : ∀ i ∈ g, (∀ v ∈ y.all, i ≠ v.addr ∧ i ≠ v.cache) → placed.lookup i = g.lookup i) :
    Placement g placed y.all.toFinset tab := by
  have each : ∀ v ∈ y.all.toFinset,
      (tab v).addr ∉ g ∧ placed.lookup (tab v).addr = some (incidentRow (tab v)) ∧
      (∀ r, g.lookup v.addr = some r → placed.lookup v.addr = some (pinned r (tab v))) ∧
      placed.lookup v.cache = some (cached v) := by
    intro v mv
    have m := List.mem_toFinset.mp mv
    by_cases retainedV : v ∈ retained
    · obtain ⟨oldV, entry, baseIndex, baseLoc, newIndex, newLoc, newCache⟩ := keep v m retainedV
      have inOld := List.mem_toFinset.mpr oldV
      refine ⟨?_, ?_, ?_, newCache.trans (prior.cache v inOld)⟩
      · apply Finmap.lookup_eq_none.mp
        rw [baseIndex, entry]
        exact Finmap.lookup_eq_none.mpr (prior.fresh v inOld)
      · rw [newIndex, entry]
        exact prior.rows v inOld
      · intro r lk
        rw [newLoc, entry]
        exact prior.loc v inOld r (baseLoc.symm.trans lk)
    · exact updated v m retainedV
  exact ⟨keys, fun v m => (each v m).1, fun _ m _ n => inj m n,
    fun v m => (each v m).2.1, fun v m => (each v m).2.2.1,
    fun v m => (each v m).2.2.2, fun i m off =>
      other i m fun v n => off v (List.mem_toFinset.mpr n)⟩

end DCH.Unified.Merger.PhysMergerFinal.CoreClosure
