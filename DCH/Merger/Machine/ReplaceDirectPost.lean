module

public import DCH.Merger.Machine.ReplaceDirectTrace

import Mathlib.Tactic

/-! The cost and the public contract refer to the exact output of one contact trace, including its cut stores and its writable shared fields. -/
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


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

variable {witness : Interpretation v}
local notation "slab_" => Interpretation.slab witness
local notation "data_" => Interpretation.storage witness
local notation "path_" => Interpretation.guide witness
local notation "interprets_" => Interpretation.Valid witness

variable {t : ContactTrace v p L}
local notation "sl_" => Interpretation.slab (ContactTrace.entry t)
local notation "store_" => Interpretation.storage (ContactTrace.entry t)
local notation "guide_" => Interpretation.guide (ContactTrace.entry t)
local notation "left_" => Switch.Lane.ports (Model.moving v)
local notation "right_" => Switch.Lane.ports (Model.fixed v)
local notation "edge_" => CutStore.edge (Switch.Lane.store (Model.moving v))
local notation "cuts_" => Switch.Lane.store (Model.fixed v)
local notation "fixed_" => Switch.Lane.tags (Model.fixed v)
local notation "out_" => ContactTrace.result t lo hi
local notation "addr_" => Model.loc v p
local notation "checked_" => Outcome.Checked (ContactTrace.finish t) store_ addr_ lo hi reuse csp
local notation "done_" => Installed (ContactTrace.write t) (ContactTrace.finish t) store_
  edge_ cuts_ fixed_ (Stations.Guide.contacts guide_) right_

theorem ContactTrace.post (ok : v.Valid) (run : t.Runs addr_ lo hi reuse)
    (step : checked_) (written : done_) : Post v p L reuse csp (out_) := by
  have good : t.next.Valid := written.next_valid step.renewed ok.bounded
  have inc : Incidences (sl_).ranges edge_ := ok.moving.guard.2.2
  have small : t.localTime≤624 := (step.start.decode run.views.rep inc t.plan).1
  have main : t.finish.work t.entry.storage lo hi+t.writeTime+1024+remaining t.plan csp≤
      v.phi csp+rate csp*(1+L.length+t.finish.result.output.length) :=
    written.paid step run.update
  have bill : t.work lo hi+t.next.phi csp≤
      v.phi csp+rate csp*(1+L.length+t.finish.result.output.length) := by
    have final_ : t.next.phi csp=remaining t.plan csp := written.next_phi csp
    unfold work
    omega
  have peak_ : t.finish.result.peak≤openPeak v.source.heap L.length+t.writeTime+
      4+t.finish.result.output.length :=
    step.public_peak t.write edge_ cuts_ fixed_ t.entry.guide.contacts right_
  have reported : t.finish.result.output.length≤(J).visible.length := by
    rw [step.renewed.report,List.length_map]
    exact List.length_filter_le ..
  refine ⟨good,good.locators,step.renewed.output,step.result.stable ok.bridge,
    step.renewed.persistent,?_,bill,?_,good.size⟩
  · rw [←run.update.init.bases]
    exact step.renewed.bases
  · apply peak_bound ok.size good.size (ok.bounded.trans (footprint_linear I)) rfl _ bill
      (ok.funds csp) reported
    unfold work
    unfold openPeak at peak_
    omega

end Direct

end DCH.Merger.Physical.PaperReplace
