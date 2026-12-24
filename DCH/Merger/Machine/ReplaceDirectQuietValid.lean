module

public import DCH.Merger.Machine.ReplaceDirectQuietTrace

import Mathlib.Tactic

/-! No shared record is rewritten in a blank interval. Its interpretation in either direction is valid after the source change. -/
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

theorem QuietTrace.valid (ok : v.Valid) (step : step_) (run : q.Runs (v.loc p) reuse)
    (frame : returned_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    q.next.Valid ∧ (extra_)≤33*L.length+691 := by
  have rep := run.views.rep
  have prior := ok.ready
  have cuts := prior.geometry.front
  have events : Recorded I v.arc.main := recorded ok.legal gp ex cuts prior.domain
  have fixed := Presented.finite_fixed (x:=q.start) q.edit rep legal gp gp' ex ex'
  obtain ⟨moving,clear⟩ := step.quiet_lane rep q.edit v.moving ok.moving rfl
  refine ⟨⟨(fixed_source I d p L).symm,frame.base,frame.eqs,frame.space ok.bounded,
    step.quiet_ready rep gp' ex' (edit:=q.edit) run.renew,?_,?_,
    ok.live.transfer (q.edit.slots v.arc.main) (ReversePatch.same run.renew.searches),
    ok.pins.blank (edit:=q.edit) prior.boundaries run.renew,frame.seen rep events fixed q.edit,
    ok.indexed.blank (edit:=q.edit) cuts run.renew⟩,Cabinet.blank_overhead (decode_cost ..) clear⟩
  · change (Switch.Lane.mk v.moving.store v.moving.tags (q.start.clearBlank v.moving.ports).ret).Valid
      (cells d q.image.A q.image.B) T v.G
    rw [frame.cells]
    exact moving
  · change v.fixed.Valid (cells (!d) q.image.A q.image.B) S v.K
    rw [frame.cells,show q.start.post.chain (!d)=cells (!d) v.source.A v.source.B by cases d <;> rfl]
    exact ok.fixed

end Direct

end DCH.Merger.Physical.PaperReplace
