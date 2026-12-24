module

public import DCH.Merger.Machine.ReplaceSymbolicReplay

import Mathlib.Tactic

/-! Creation, followed by any legal sequence, including shared inputs and degenerate chains. Every setting still supported at return reproduces the whole run, with the same clock and allocation log. -/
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

open PaperReplace.Extended (Request finish budget)
variable {cs : List Request} {c : Request} {z : State scale} {last : LocatorTable}
variable {es : List Entry}

def Actual (s : Setting) (I : Inputs) (cs : List Request) (start : Entry) (es : List Entry)
    (z : Concrete s) (last : Point → ℕ) :=
  ∃r,(Specialized.ops s).create I.left I.right r ∧ Specialized.Created s I r ∧
    receipt (s:=s) 0 r=start ∧ Replay s I r.state (Tie.Book.first I) cs z last es

theorem realization (legal : I.Legal) (build : (ops scale).create I.left I.right out)
    (trace : Walk scale I out.state (table out.state first_) cs z last es) (m : s∈z.support) :
    Actual s I cs (record 0 out) es (z.view s m) last.locate := by
  obtain ⟨a,replay⟩ := trace.replay m
  obtain ⟨domain,call⟩ := build s a
  exact ⟨_,call,Specialized.create_correct domain legal call,receipt_eq _ a,replay⟩

theorem sequence (scale : Scale) (legal : I.Legal) (safe : Legal I cs) :
    ∃start z last es, (ops scale).create I.left I.right start ∧
      start.output=I.visible.map first_ ∧ start.peak≤ initial_ ∧
      Walk scale I start.state (table start.state first_) cs z last es ∧
      Rep z (finish I cs) last ∧ es.length=cs.length ∧
      start.time+ticks es+z.credit≤rate_*(1+I.left.length+I.right.length+budget I cs) ∧
      ∀s,∀m : s∈z.support,Actual s I cs (record 0 start) es (z.view s m) last.locate := by
  obtain ⟨start,build⟩ := create_total scale legal
  obtain ⟨ok,order,paid,peak⟩ := create_correct legal build
  obtain ⟨z,last,es,trace⟩ := walk ok safe
  obtain ⟨valid,extent,bound⟩ := trace.paid
  refine ⟨start,z,last,es,build,order,peak,trace,valid,extent,?_,fun _ m => realization legal build trace m⟩
  rw [Nat.mul_add rate_ (1+I.left.length+I.right.length)]
  omega

theorem finite_sequence (legal : I.Legal) (safe : Legal I cs) :
    ∃s start es z last, Actual s I cs start es z last ∧ es.length=cs.length ∧
      Specialized.rep s z (finish I cs) last ∧
      start.time+ticks es+z.phi≤rate_*(1+I.left.length+I.right.length+budget I cs) := by
  obtain ⟨scale⟩ := scales
  obtain ⟨_,z,_,_,_,_,_,_,ok,extent,paid,each⟩ := sequence scale legal safe
  refine ⟨_,_,_,_,_,each _ z.selected,extent,(ok.members _ z.selected).2,?_⟩
  rw [(z.uniform _ z.selected).1]
  exact paid

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
