module

public import DCH.Merger.Machine.ReplaceSymbolicOperations

import Mathlib.Tactic

/-! Existence and universal correctness of symbolic creation. Natural resource bounds give uniform finite ranges for every observed count, including the initial endowment. -/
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

theorem create_total (scale : Scale) (legal : I.Legal) : ∃out,(ops scale).create I.left I.right out := by
  refine gather (R:=Build I) (I.visible.map first_)
    (initial_,initial_,initial_,initial_,Tie.Book.initialCount I) ?_
  filter_upwards [scale.covers I.points] with s sub
  obtain ⟨raw,run⟩ := Specialized.create_total sub legal
  have ok := Specialized.create_correct sub legal run
  have work : raw.time≤ initial_ := (Nat.le_add_right _ _).trans ok.cost
  have pot : raw.state.phi≤ initial_ := (Nat.le_add_left _ _).trans ok.cost
  exact ⟨raw,⟨sub,run⟩,ok.output,work,ok.peak,pot,Specialized.live ok.valid,ok.counter.le⟩

theorem create_correct (legal : I.Legal) (run : (ops scale).create I.left I.right out) :
    Rep out.state I (table out.state first_) ∧ out.output=I.visible.map first_ ∧
    out.time+out.state.credit≤ initial_ ∧ out.peak≤ initial_ := by
  have each (s) (m : s∈out.state.support) : Specialized.Created s I (project out s m) :=
    Specialized.create_correct (run s m).1 legal (run s m).2
  have root := each _ out.state.selected
  have paid : out.time+(out.state.view _ out.state.selected).phi≤ initial_ := root.cost
  rw [(out.state.uniform _ out.state.selected).1] at paid
  exact ⟨⟨legal,rfl,fun s m => ⟨(run s m).1,(each s m).valid⟩⟩,root.output,paid,root.peak⟩

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
