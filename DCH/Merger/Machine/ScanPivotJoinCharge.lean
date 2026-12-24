module

public import DCH.Merger.Machine.ReplaceDirectTurn
public import DCH.Splitter.ProbeJoinBank
import Mathlib.Tactic

/-! Every direct side exchange releases a unit per untransferred item on its actual retained three-block handles. This is an accounting identity on the records, without traversing their description. -/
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




open OracleArray.ProbeTree.Junction

def Model.deque (v : Model I d X) := due (Exchange.outside v.arc.rev)

private theorem balance_deque {s t : Finset Point} {a b k n m : ℕ}
    (bill : a+n≤b) (I : Inputs) (d : Bool) (csp : ℕ) :
    balance I d s t k a csp m+n ≤ balance I d s t k b csp m := by
  have lt : a≤b := by omega
  have left : directPotential I d s t k a csp prepareScale m ≤
      directPotential I d s t k b csp prepareScale m := by
    unfold directPotential dualPotential replacementPotential archivePotential
    gcongr
  have h : archivePotential (I.side (!d)).toFinset (I.side d).toFinset s t k a csp+n ≤ archivePotential (I.side (!d)).toFinset (I.side d).toFinset s t k b csp := by
    unfold archivePotential
    omega
  unfold balance reserve
  have pay {x y : ℕ} (p : x+n≤y) (z : ℕ) : (z+1)*(214*x)+n ≤ (z+1)*(214*y) := by
    have growth := Nat.mul_le_mul_left z (show 214*x≤214*y by omega)
    rw [Nat.add_mul z,Nat.add_mul z]
    omega
  have ready := pay h installScale
  omega

theorem Model.Turn.deque {z : Model I (!d) (I.side d).toFinset} {elapsed : ℕ}
    (run : Model.Turn I d w z elapsed) (ok : w.Valid) (csp : ℕ) :
    z.phi csp+w.deque≤w.phi csp := by
  cases run with
  | roots v a same =>
    obtain ⟨one,two,_,eq⟩ := same.account ok.ready
    change balance I (!d) a.main.selected (a.rev.selections.image PointCertificate.origin)
      a.main.energy a.rev.energy csp (Spine.credit a.main a.rev)+_≤_
    unfold Model.phi
    rw [←balance_swap I d,one,two,eq,Spine.credit_turn same.toSwapped]
    exact balance_deque (exchange same.toSwapped) I d csp

end Direct
end DCH.Merger.Physical.PaperReplace
