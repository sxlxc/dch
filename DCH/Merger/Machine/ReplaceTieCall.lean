module

public import DCH.Merger.Machine.ReplaceTieReplace

import Mathlib.Tactic

/-! One complete invocation from the two original lists, with no nondegeneracy assumptions or supplied certificate. The chosen interpretation is shared by Create, the read and Replace. -/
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


namespace Direct.Specialized
open Tie
open PaperReplace.Extended (lift_bound)
open PaperReplace.Extended.Adapter
open Labelled (Manager Allowed Managed)
variable {Y : Inputs} {R : Finset Point} {f : Rim.Frame}

variable {s : Setting} {v : Manager s.inner} {name : Point → ℕ} {ans : CallResult (Manager s.inner)}
local notation "before_" => Rim.Frame.pad (Setting.outer s) I
local notation "after_" => Rim.Frame.pad (Setting.outer s) (I.replace d p L)
local notation "fits_" => LE.le I.points (Setting.domain s)
local notation "fitsNext_" => LE.le (Inputs.points (I.replace d p L)) (Setting.domain s)
local notation "origin_" => Tie.Book.first I
local notation "fresh_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))

theorem one_call (ok : I.Legal) (edit : LegalReplace I d p L) :
    ∃s : Setting,∃start ans,(ops s).create I.left I.right start ∧
      Created s I start ∧ (ops s).read start.state (origin_ p)=some p ∧
      (ops s).replace start.state d (origin_ p) L ans ∧
      Returned s start.state I (J) origin_ L ans := by
  obtain ⟨s,eq⟩ := realize (I.points∪(J).points)
  have sub : I.points⊆s.domain := eq.symm ▸ Finset.subset_union_left
  have after : (J).points⊆s.domain := eq.symm ▸ Finset.subset_union_right
  obtain ⟨start,run⟩ := create_total sub ok
  have created := create_correct sub ok run
  obtain ⟨ans,exec,post⟩ := replace sub after ok created.valid edit
  exact ⟨s,start,ans,run,created,(read sub created.valid edit.exposed).1,exec,post⟩

end Direct.Specialized

end DCH.Merger.Physical.PaperReplace
