module

public import DCH.Merger.Machine.ReplaceSymbolicCreate

import Mathlib.Tactic

/-! An arbitrary legal replacement is admitted after any represented prefix. All interpretations of the returned merger use the prior representation at the same scale, including its previous credit and live names. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

variable {scale : Scale} {w : State scale} {s : Setting} {out : CallResult (State scale)}
  {loc : LocatorTable} {R : Relation}
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter scale))

local notation "rate_" => Specialized.rate
local notation "first_" => Tie.Book.first I
local notation "before_" => 1+I.left.length+I.right.length
local notation "initial_" => Specialized.rate*(1+I.left.length+I.right.length)
local notation "actual_" => Operations.replace (ops scale) w d (LocatorTable.locate loc p) L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "newNames_" => Tie.Book.extend (State.serial w) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))

theorem replace_total (ready : Rep w I loc) (edit : LegalReplace I d p L) :
    ∃out,actual_ out := by
  let work := w.credit+rate_*(1+L.length+(report_).length)
  let peak := rate_*(1+I.left.length+I.right.length+L.length)
  let space := rate_*(1+(J).left.length+(J).right.length)
  refine gather (R:=Edit w d (loc.locate p) L) ((report_).map newNames_)
    (work,peak,work,space,w.serial+(report_).length) ?_
  have good : ∀ᶠ s in arena_,s∈w.support := w.large
  filter_upwards [good,scale.covers L.toFinset] with s m fresh
  obtain ⟨sub,valid⟩ := ready.members s m
  obtain ⟨raw,exec,post⟩ := Specialized.replace sub (fits sub fresh) ready.legal valid edit
  obtain ⟨credits,_,names⟩ := w.uniform s m
  have charge := post.work
  rw [credits,post.ordered,List.length_map] at charge
  have output := post.ordered
  have counter := post.counter
  rw [names] at output counter
  exact ⟨raw,⟨fresh,m,exec⟩,output,(Nat.le_add_right _ _).trans charge,post.peak,
    (Nat.le_add_left _ _).trans charge,post.resident,counter.le⟩

theorem replace_correct (ready : Rep w I loc) (edit : LegalReplace I d p L) (run : actual_ out) :
    Rep out.state (J) (table out.state newNames_) ∧ out.output=(report_).map newNames_ ∧
    (∀q∈I.visible,q∈(J).visible → newNames_ q=loc.locate q) ∧
    out.time+out.state.credit≤w.credit+rate_*(1+L.length+out.output.length) ∧
    out.peak≤rate_*(1+I.left.length+I.right.length+L.length) := by
  have each (s) (m : s∈out.state.support) :
      (J).points⊆s.domain ∧ Specialized.rep s (out.state.view s m) (J) newNames_ := by
    obtain ⟨fresh,prior,exec⟩ := run s m
    obtain ⟨sub,valid⟩ := ready.members s prior
    have region := fits (d:=d) (p:=p) sub fresh
    have post := Specialized.replace_correct sub region ready.legal valid edit exec
    have after := post.valid
    rw [(w.uniform s prior).2.2] at after
    exact ⟨region,after⟩
  obtain ⟨fresh,prior,exec⟩ := run _ out.state.selected
  obtain ⟨sub,valid⟩ := ready.members _ prior
  have post := Specialized.replace_correct sub (fits sub fresh) ready.legal valid edit exec
  have report := post.ordered
  have held := post.stable
  obtain ⟨credit,_,serial⟩ := w.uniform _ prior
  rw [serial] at report held
  have cost : out.time+(out.state.view _ out.state.selected).phi≤(w.view _ prior).phi+
      rate_*(1+L.length+out.output.length) := post.work
  rw [credit,(out.state.uniform _ out.state.selected).1] at cost
  exact ⟨⟨edit.result,rfl,each⟩,report,held,cost,post.peak⟩

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
