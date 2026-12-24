module

public import DCH.Merger.Machine.ReplaceSymbolicPath

import Mathlib.Tactic

/-! One represented Replace call on either side, with the actual queue execution, a reusable result and all parts of the public time and space contract. -/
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
namespace Online.Search
open Augment (Invocation TraceForm)
open Direct.Symbolic.Uniform (Projected Tagged Step Tags)
open Labelled (Core)
variable {s : Setting} {A : Finset Point} {b u : Core s.inner} {a : Invocation s}
  {v : State scale} {loc : LocatorTable} {out : CallResult (State scale)}
local notation "after_" => I.replace d p L
local notation "range_" => Inputs.points I ∪ Inputs.points (Inputs.replace I d p L)
local notation "charge_" => Uniform.potential meter
local notation "unit_" => Uniform.rate meter
local notation "machine_" => Uniform.ops meter

structure Returned (v : State scale) (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (loc : LocatorTable) (out : CallResult (State scale)) (next : LocatorTable) : Prop where
  ran : (machine_).replace v d (loc.locate p) L out
  internal : Path I d p L loc v out
  ready : Rep out.state (I.replace d p L) next
  ordered : out.output=(I.report (I.replace d p L)).map next.locate
  decoded : out.output.map ((machine_).read out.state)=(I.report (I.replace d p L)).map some
  kept : ∀q∈I.visible,q∈(I.replace d p L).visible → next.locate q=loc.locate q
  work : out.time+charge_ out.state≤charge_ v+unit_*(1+L.length+(I.report (I.replace d p L)).length)
  peak : out.peak≤unit_*(1+I.left.length+I.right.length+L.length)
  live : (machine_).space out.state≤unit_*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

theorem all_calls (ready : Rep v I loc) (edit : LegalReplace I d p L)
    (run : (machine_).replace v d (loc.locate p) L out) :
    ∃next,Returned v I d p L loc out next := by
  obtain ⟨next,valid,order,held,cost,peak⟩ := specification.replace_correct v I loc ready d p L edit out run
  rw [order,List.length_map] at cost
  refine ⟨next,run,path ready edit run,valid,order,?_,held,cost,peak,specification.live _ _ _ valid⟩
  rw [order,List.map_map]
  exact List.map_congr_left fun q m => valid.locators.2 q (List.mem_filter.mp m).1

theorem one_call (ready : Rep v I loc) (edit : LegalReplace I d p L) :
    ∃out next,Returned v I d p L loc out next := by
  obtain ⟨out,run⟩ := specification.replace_total v I loc ready d p L edit
  exact ⟨out,all_calls ready edit run⟩

theorem creation (ok : I.Legal) :
    ∃out loc,(machine_).create I.left I.right out ∧ Rep out.state I loc ∧
      out.output=I.visible.map loc.locate ∧
      out.output.map ((machine_).read out.state)=I.visible.map some ∧
      out.time+charge_ out.state≤unit_*(1+I.left.length+I.right.length) ∧
      out.peak≤unit_*(1+I.left.length+I.right.length) ∧
      (machine_).space out.state≤unit_*(1+I.left.length+I.right.length) := by
  obtain ⟨out,run⟩ := specification.create_total I ok
  obtain ⟨loc,valid,order,paid,peak⟩ := specification.create_correct I ok out run
  refine ⟨out,loc,run,valid,order,?_,paid,peak,specification.live _ _ _ valid⟩
  rw [order,List.map_map]
  exact List.map_congr_left fun q m => valid.locators.2 q m

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
