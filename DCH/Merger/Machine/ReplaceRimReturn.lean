module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimCreate

/-! The disappearing pivot can be an extreme point, the last
point on its input, or an interior vertex. The execution is over a
fixed finite history of coordinates, with disjoint inputs in general
position. Selection of the eight padding points is external to the
timed trace. -/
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

theorem replace (h : f.Suitable R) (ready : Valid f I w)
    (old : Domain R I) (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃out : CallResult (Reclaim.Depot (B) d X),
      Reclaim.Run w (w.loc.locate p) L (fun _ => none) 125 out ∧ Returned I (J) w L out := by
  obtain ⟨ret,run,post⟩ := execute h ready old legal new_
  exact ⟨ret,run,finished h ready old new_ post⟩

structure Completed (f : Rim.Frame) (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (old : CallResult (Home f I d))
    (out : CallResult (Reclaim.Depot (f.pad (I.replace d p L)) d ((f.pad I).side (!d)).toFinset)) : Prop where
  build : Create f I d old
  created : Created f I d old
  pivot : old.state.loc.deref (old.state.loc.locate p)=some p
  execute : Reclaim.Run old.state (old.state.loc.locate p) L (fun _ => none) 125 out
  post : Returned I (I.replace d p L) old.state L out

theorem one_call (initial : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    ∃f old out,Completed f I d p L old out := by
  let R := I.points∪(J).points
  obtain ⟨f,h⟩ := Rim.Frame.choose R
  have before : Domain R I := ⟨Finset.subset_union_left,initial,gp,ex⟩
  have after : Domain R (J) := ⟨Finset.subset_union_right,legal.result,gp',ex'⟩
  obtain ⟨old,run,ok⟩ := create d h before
  obtain ⟨out,exec,post⟩ := replace h ok.valid before legal after
  exact ⟨f,old,out,run,ok,ok.locators p legal.exposed,exec,post⟩

end Extended

end DCH.Merger.Physical.PaperReplace
