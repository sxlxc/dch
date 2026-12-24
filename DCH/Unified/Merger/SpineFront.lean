module
public import DCH.Unified.Merger.SpineFront.FivePins
public import DCH.Unified.Merger.SpineFront.ClearedSlots
public import DCH.Unified.Merger.SpineFront.Obstruction
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-!
`SurvivingCutPins` separates immutable definitions from live lane guards.
`EditGuards` states the bracketing requirement for a particular edit.
Deletion satisfies it unconditionally. Nonempty packets need guard
control, supplied at creation by the two initial chord families.
`spineFront_runs` packages the single-heap result, full-lane search bracket,
incident cleanup and reserve bound. `PostFront.lanes` gives the predecessor,
successor, cache backlink and locator payload at every position on both lanes.
`PostFront.targets` identifies the surviving cut named by each shortcut word.
The snapshot precedes `spineSlabRoutine`
so that the final pass can disconnect and retire damaged crossings even when
the pivot has already been released. `PostFront.retirement` and
`PostFront.cleared_slots` give the corresponding physical lookup facts.

`obstruction_after_slab` exhibits a reachable deletion for which the edited
lane and the surviving shortcut family rule out `FixedCutEndpoints`.
`no_total_front` proves the obstruction even without any machine bounds.
-/

#print axioms PostSlab.decision
#print axioms PostSlab.release_marked
#print axioms PostSlab.flip_run
#print axioms spineSlab_runs
#print axioms reachable
#print axioms no_total_front
#print axioms obstruction_after_slab
#print axioms five_pins
#print axioms Forecast.guard_rows
#print axioms Forecast.guards
#print axioms slabAndRetireCut_runs
#print axioms slabAndSplice_runs
#print axioms slabSpliceAndPin_runs
#print axioms guardedEdit_runs
#print axioms five_spliced
#print axioms ownerEdit_runs
#print axioms Edited.lanes
#print axioms Edited.targets
#print axioms spineFront_runs
#print axioms PostFront.retirement
#print axioms PostFront.cleared_slots
#print axioms five_front

end DCH.Unified.Merger.SpineFront
