module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimWalk

/-! An entire finite sequence of edits on a chosen side. Charge
the initial construction once, telescope through every intermediate
state and retain a valid depot at the end. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Seeding Rim Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Extended
variable {f : Rim.Frame} {R X : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

variable {w : Reclaim.Depot (Rim.Frame.pad f I) d X}

variable {cs : List Request} {z : Reclaim.Depot (Rim.Frame.pad f Y) d X} {n : ℕ}

private theorem prepaid {i k u v m c b : ℕ}
    (start : i+k≤c*m) (run : u+v≤k+Reclaim.rate 125*b) :
    i+u+v≤c*m+Reclaim.rate 125*b := by omega

theorem sequence (initial_ : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (safe : Safe I cs) (side : SameSide d cs) :
    ∃ (f : Rim.Frame) (out : CallResult (Home f I d))
      (last : Reclaim.Depot (f.pad (finish I cs)) d ((f.pad I).side (!d)).toFinset) (work : ℕ),
    Create f I d out ∧ Created f I d out ∧ Walk f d _ out.state cs last work ∧
      Valid f (finish I cs) last ∧ last.loc.Valid (finish I cs) ∧
      out.time+work+last.phi 125≤newRate*(1+I.left.length+I.right.length)+Reclaim.rate 125*budget I cs := by
  obtain ⟨f,h⟩ := Rim.Frame.choose (targets I cs)
  have ok : Domain (targets I cs) I := ⟨initial I cs,initial_,gp,ex⟩
  obtain ⟨out,run,start⟩ := create d h ok
  obtain ⟨last,work,trace,good,read⟩ := walk h ok start.valid safe (Finset.Subset.refl _) side
  exact ⟨f,out,last,work,run,start,trace,good,read,prepaid start.cost trace.paid⟩

end Extended

end DCH.Merger.Physical.PaperReplace
