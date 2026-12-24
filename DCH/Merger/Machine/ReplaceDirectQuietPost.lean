module

public import DCH.Merger.Machine.ReplaceDirectQuietValid

import Mathlib.Tactic

/-! Settle the no-contact call, with all surviving locators and the same state potential as in the contact case. -/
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

variable {q : QuietTrace v p L lo hi}
local notation "old_" => Interpretation.slab (QuietData.entry q)
local notation "step_" => Open (QuietData.start q) (Model.loc v p) lo hi reuse
local notation "returned_" => QuietFrame (QuietData.start q) (QuietData.image q) (QuietData.call q) csp
local notation "next_" => QuietTrace.next q
local notation "time_" => QuietTrace.time q
local notation "extra_" => Cabinet.blankExtra (QuietData.start q) (Switch.Lane.ports (Model.moving v))
  (CutStore.edge (Switch.Lane.store (Model.moving v)))

theorem QuietTrace.post (ok : v.Valid) (step : step_) (run : q.Runs (v.loc p) reuse)
    (frame : returned_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    Post v p L reuse csp q.result (quietRate csp) := by
  obtain ⟨after_,overhead⟩ := QuietTrace.valid ok step run frame legal gp gp' ex ex'
  have bill : q.time+q.next.phi csp≤v.phi csp+quietRate csp*(1+L.length+q.call.output.length) :=
    frame.paid legal (edit:=q.edit) run.renew overhead
  have reported : q.call.output.length≤(J).visible.length := by
    rw [frame.report,List.length_map]
    exact List.length_filter_le ..
  refine ⟨after_,after_.locators,frame.report,?_,frame.frame.common,?_,bill,?_,after_.size⟩
  · intro a old now
    have base := ok.bridge
    unfold SourceImage.links at base
    exact (frame.frame.names _ now).trans (q.start.post.allHandles a (base.coordinates.mpr old)).1
  · rw [←step.reads.bases]
    change (basesOf v.source.A v.source.B).update (basesOf q.image.A q.image.B) _ _ _ _
    have l : q.image.A=q.start.post.chain false := run.cells false
    have r : q.image.B=q.start.post.chain true := run.cells true
    rw [l,r]
    obtain ⟨_,prior⟩ := ok.bridge.ready
    obtain ⟨_,_,bridge⟩ := frame.frame.renewed
    obtain ⟨_,updated⟩ := bridge.ready
    exact q.start.post.source_bases prior updated
  · have bound : q.call.peak≤openPeak v.source.heap L.length+q.time+4+q.call.output.length := by
      have used := frame.peak
      have peak₀ := run.splice.size
      omega
    exact peak_bound ok.size after_.size (ok.bounded.trans (footprint_linear I)) rfl
      bound bill (ok.funds csp) reported

end Direct

end DCH.Merger.Physical.PaperReplace
