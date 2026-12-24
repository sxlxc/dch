module

public import DCH.Unified.RoundWiring
public import DCH.Unified.Bootstrap.Functor.Assemble
public import DCH.Unified.Bootstrap.Functor.DeleteData

/-! The physical bootstrap of a polymorphic secondary.

* `Functor.Valid` in `EpochState` ties the ticket
  dictionary, primary rows and navigation heap to a tagged phase and its
  cost shadow. `Functor.Packed` also owns the two cabinet rows.
* `AddUpdate` and `EraseUpdate` prove the primary transitions. `StageAdd`
  and `StageErase` prepare their journals. `Commit` runs the journal,
  releases its allocation pool and scratch row, and recovers the invariant.
* The proofs from `Registry` through `NavJournal` strengthen the navigation
  invariants to control registry fields 6 through 9 across the existing
  hardware routines. Line descriptors use fields 6 and 7 for bound keys.
* `InsertData` and `DeleteData` give the framed transitions and amortized
  bounds. `StepOps` adds cabinet access. `Assemble` supplies lazy creation,
  doubling with live-point reload, queries and teardown.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap

/-- Lift any physical secondary through one tagged round. -/
def bootstrap (M : PhysMerger) (J : PhysJoinDelete M) :
    DCH.Unified.RoundWiring.BootstrapFn M J :=
  fun dir mon S =>
    Functor.assemble dir mon
      (Functor.insert_lift (Functor.addData_runs J S mon))
      (Functor.erase_lift (Functor.eraseData_runs J S mon))

end DCH.Unified.Bootstrap
