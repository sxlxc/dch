module

public import DCH.Merger.ClipNavigationStep
public import DCH.Merger.ClippedOwnerFinger
import Mathlib.Tactic

/-! Publish the moving extents through stable shortcut handles together
with the updated source marks. Any represented source occurrence can
start another update, including one beyond the previous edit window. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

structure AddressIndex (S T : Finset Point) (H : Finset Shortcut) (marks : List MarkedVertex)
    (ranges : List CutGuard) (read : Shortcut→CutGuard) : Prop where
  geometry : Rep S T H marks
  extents : CreateShortcuts.Extents T H ranges
  handles : ShortcutExtentRepair.Addressed ranges read

theorem AddressIndex.predecessor {S T H marks ranges read} (a : AddressIndex S T H marks ranges read)
    (v : MarkedVertex) (mem : v∈marks) : Predecessor (discretize T H) v.p.1 (predecessorOf v read) :=
  predecessorOf_correct v (mem_upperChain.mp (a.geometry.points ▸ List.mem_map_of_mem mem)) (a.geometry.owners v mem)
    a.geometry.separate a.extents read a.handles

theorem AddressIndex.update {S V U H marks ranges read} (a : AddressIndex S V H marks ranges read)
    (c : Cursor) (L : List Point) (shape : c.chain=marks) (edit : (c.view L).Valid V U) (shrink : upperClosure U⊆upperClosure V) :
    let owners := c.owners L
    let changed := apply c L
    let jobs := ShortcutExtentRepair.writes owners read
    let nextRanges := ranges.filterMap (ShortcutExtentRepair.after jobs)
    let nextRead := ShortcutExtentRepair.advanceRead jobs read
    let next := retain H changed.discard
    AddressIndex S U next changed.chain nextRanges nextRead ∧ jobs.length≤3 ∧
      changed.visits+ShortcutExtentRepair.visits (c.view L) changed.discard read owners.candidates≤21*L.length+73 ∧
      (∀v∈changed.chain,Predecessor (discretize U next) v.p.1 (predecessorOf v nextRead)) := by
  have here : Rep S V H c.chain := shape ▸ a.geometry
  have step := apply_correct c L here edit shrink
  obtain ⟨idx,count,cost,handle⟩ := ShortcutExtentRepair.publish_addressed c L here a.extents read a.handles edit shrink
  let result := apply c L
  let jobs := ShortcutExtentRepair.writes (c.owners L) read
  have next : AddressIndex S U (retain H result.discard) result.chain (ranges.filterMap (ShortcutExtentRepair.after jobs))
      (ShortcutExtentRepair.advanceRead jobs read) := ⟨step.1,idx,handle⟩
  have visits := step.2.2.2.2.2.1
  change ShortcutExtentRepair.visits (c.view L) (apply c L).discard read (c.owners L).candidates≤_ at cost
  exact ⟨next,count,by omega,next.predecessor⟩

end DCH.Merger.ApplyShortcuts
