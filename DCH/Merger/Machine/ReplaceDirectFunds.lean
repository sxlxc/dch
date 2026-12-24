module

public import DCH.Merger.Machine.ReplaceDirectSpace

import Mathlib.Tactic

/-! Initial credit is linear in the number of input vertices. A call can therefore spend only linear transient space even when the reported interval grows. -/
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

def endowment (csp : ℕ) :=
  4*(Startup.bridgeRate csp+(directScale prepareScale+1)*(214*Startup.archival csp)+
    58*3+40*8412)+(1700*46400*3+(installScale+1)*(214*Startup.archival csp))

theorem Model.Valid.funds (ok : w.Valid) (csp : ℕ) :
    w.phi csp≤endowment csp*(I.left.length+I.right.length) := by
  have source := ok.fixedSet
  subst X
  have arc := Startup.reserve_bound (I:=I) (d:=d) ok.ready csp
  have col : columnPotential S V≤3*(I.left.length+I.right.length) := by
    rw [Nat.mul_comm]
    exact (certificatePotential_le _ _ _ _ _).trans (Nat.mul_le_mul_right _ (source_count I d))
  have credit := Spine.credit_bound w.arc.main w.arc.rev ok.volume (source_count I d)
  unfold Model.phi balance directPotential dualPotential replacementPotential reserve endowment
  simp only [Nat.add_mul _ _ (I.left.length+I.right.length),Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Startup.repair_bound I _ csp) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ arc)))
    (Nat.mul_le_mul_left _ col)) (Nat.mul_le_mul_left _ credit)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ col))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ arc)))

end Direct

end DCH.Merger.Physical.PaperReplace
