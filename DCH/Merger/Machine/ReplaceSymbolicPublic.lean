module

public import DCH.Merger.Machine.ReplaceSymbolicMeter
public import DCH.Merger.Machine.ReplaceUniformSequence
public import DCH.Merger.Machine.ReplaceAugmentPath

import Mathlib.Tactic

/-! Both public directions of Replace, including tagged comparisons, ordered reports, stable locator lookup, the residual potential and the live and peak space bounds. -/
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
open Tie (Payload)
variable {s : Setting} {D : Finset Payload} {j : Journal}
  {X : Finset Point} {w : Model I d X} {a : Active I} {img : SourceImage Y}
  {reuse : Point → Option ℕ} {csp : ℕ}

def meter : Uniform.Meter where
  rate := max initialRate (augmentation.rate*3)
  extra s v := augmentation.extra s v.core.raw
  added := augmentation.Added
  cap s v := (cap s v).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  calls I d p L ok legal := by
    filter_upwards [augmentation.added_spec I d p L ok legal] with s bound v name ans sub sub' rep run
    obtain ⟨total,cost⟩ := bound v name ans sub sub' rep run
    exact ⟨total,fun k pay => (cost k pay).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right ..)) _)⟩

theorem specification :
    Merger.Spec (Uniform.ops meter) Rep (Uniform.potential meter) (Uniform.rate meter) :=
  Uniform.spec meter

theorem replace {v : State scale} {loc : LocatorTable}
    (represented : Rep v I loc) (legal : LegalReplace I d p L) :
    ∃out,(Uniform.ops meter).replace v d (loc.locate p) L out ∧
    ∃next,Rep out.state (J) next ∧
      out.output=(I.report (J)).map next.locate ∧
      out.output.map ((Uniform.ops meter).read out.state)=(I.report (J)).map some ∧
      (∀q∈I.visible,q∈(J).visible → next.locate q=loc.locate q) ∧
      out.time+Uniform.potential meter out.state≤
        Uniform.potential meter v+Uniform.rate meter*(1+L.length+(I.report (J)).length) ∧
      out.peak≤Uniform.rate meter*(1+I.left.length+I.right.length+L.length) ∧
      (Uniform.ops meter).space out.state≤Uniform.rate meter*(1+(J).left.length+(J).right.length) :=
  Uniform.replace meter represented legal

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
