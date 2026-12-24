module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceMixedWalk
public import DCH.Merger.Machine.ReplaceMixedCreate

/-! Creation followed by an arbitrary finite history. Report the separate directory rebuilding charge, which vanishes for a fixed choice of side. -/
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

namespace Mixed
open Threaded (Model)
variable {g : Bool} {U : Finset Point} {cs : List Request} {n : ℕ}

variable {w : Mounted f I} {z : Mounted f Y} {c : Request}

def mount (out : CallResult (Home f I d)) : Mounted f I :=
  ⟨d,_,out.state⟩

theorem sequence (d : Bool) (initial_ : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (safe : Safe I cs) :
    ∃ (f : Rim.Frame) (out : CallResult (Home f I d)) (last : Mounted f (finish I cs)) (work : ℕ),
      Create f I d out ∧ Created f I d out ∧ Walk f (mount out) cs last work ∧
      last.Ready ∧ last.loc.Valid (finish I cs) ∧
      out.time+work+last.phi≤newRate*(1+I.left.length+I.right.length)+
        Model.fee 125*budget I cs+fee*turns d I cs := by
  obtain ⟨f,h⟩ := Rim.Frame.choose (targets I cs)
  have ok : Domain (targets I cs) I := ⟨initial I cs,initial_,gp,ex⟩
  obtain ⟨out,run,start⟩ := create d h ok
  obtain ⟨last,work,trace,good,read⟩ := walk (w:=mount out) h ok start.valid safe (Finset.Subset.refl _)
  refine ⟨f,out,last,work,run,start,trace,good,read,?_⟩
  have bill := trace.paid
  change work+last.phi≤out.state.phi 125+Model.fee 125*budget I cs+fee*turns d I cs at bill
  have init := start.cost
  omega

end Mixed

end Extended

end DCH.Merger.Physical.PaperReplace
