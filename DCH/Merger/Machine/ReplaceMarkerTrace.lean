module

public import DCH.Merger.Machine.ReplaceTableTrace
public import DCH.Merger.Machine.ReplaceMarkerCall
public import DCH.Merger.SearchSpineCacheBlank

/-! Record the crossing pointer attached to a station. A blank
splice leaves every pointer in place, even at the terminal header. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


variable {book now : Spine.PinTables}

variable {ids next : Spine.Markers}

theorem blank_labels (t : Cabinet.BlankTrace f₀ p L lo hi) (prior : f₀.arc.labelled ids) :
    t.result.state.arc.labelled ids := by
  change Spine.Labelled (t.edit.sites f₀.arc.forward) ids (publicEvent f₀.arc.owners)
  have same : crossingPoints (t.edit.sites f₀.arc.forward)=crossingPoints f₀.arc.forward := by
    simp only [crossingPoints,t.edit.records,List.filterMap_cons,List.filterMap_map,
      Function.comp_def,t.edit.key]
  intro q m
  rw [t.edit.point]
  exact prior q (same ▸ m)

theorem result_charge (tr : Cabinet.Trace f₀ p L) :
    tr.repair.res.time≤tr.result.time ∧ tr.repair.res.peak≤tr.result.peak := by
  simp only [Cabinet.Trace.result,Cabinet.Trace.main,appendWork,RepairTrace.withShells,
    RepairTrace.withPorts,RepairTrace.threaded,RepairTrace.both,RepairTrace.fwd,RepairTrace.out,chargePass]
  constructor <;> omega

structure Posted (f : Cabinet I d X) (L : List Point) (csp : ℕ)
    (b : CallResult (Depot Y d X)) (h : ReversePatch.Links.Store)
    (now : Spine.PinTables) (next : Spine.Markers) (fresh : Spine.Cache) (bill : ℕ) : Prop where
  cache : b.state.cabinet.arc.cached d h fresh
  indices : b.state.cabinet.arc.labelled next
  finished : ∃time,Completed f L csp b h now time ∧
    bill≤1100*time+3*b.time+200 ∧ bill≤1100*time+3*b.peak+200

end Threaded

end DCH.Merger.Physical.PaperReplace
