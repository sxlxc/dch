module

public import DCH.Merger.Machine.ReplaceSymbolicReplace

import Mathlib.Tactic

/-! The merger interface for the symbolic execution relation. No general-position, disjointness, side-selection, guard or future-domain premise is added to the public contract. -/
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

theorem spec (scale : Scale) : Merger.Spec (ops scale) Rep State.credit Specialized.rate where
  locators _ _ _ ok := ok.locators
  live _ _ _ ok := ok.live
  create_total _ ok := create_total scale ok
  create_correct _ ok _ run := ⟨_,create_correct ok run⟩
  replace_total _ _ _ ready _ _ _ edit := replace_total ready edit
  replace_correct _ _ _ ready _ _ _ edit _ run := ⟨_,replace_correct ready edit run⟩

theorem merger : ∃ (σ : Type) (ops : Operations σ) (rep : σ → Inputs → LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ),Merger.Spec ops rep φ C := by
  obtain ⟨scale⟩ := scales
  exact ⟨_,_,_,_,_,spec scale⟩

theorem replace (ready : Rep w I loc) (edit : LegalReplace I d p L) :
    ∃out,actual_ out ∧ ∃next,Rep out.state (J) next ∧
      out.output=(report_).map next.locate ∧
      out.output.map ((ops scale).read out.state)=(report_).map some ∧
      (∀q∈I.visible,q∈(J).visible → next.locate q=loc.locate q) ∧
      out.time+out.state.credit≤w.credit+rate_*(1+L.length+(report_).length) ∧
      out.peak≤rate_*(1+I.left.length+I.right.length+L.length) ∧
      (ops scale).space out.state≤rate_*(1+(J).left.length+(J).right.length) := by
  obtain ⟨ans,run⟩ := replace_total ready edit
  obtain ⟨valid,order,held,cost,peak⟩ := replace_correct ready edit run
  rw [order,List.length_map] at cost
  refine ⟨ans,run,_,valid,order,?_,held,cost,peak,valid.live⟩
  rw [order,List.map_map]
  exact List.map_congr_left fun q m => valid.locators.2 q (List.mem_filter.mp m).1

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
