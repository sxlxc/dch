module

public import DCH.Merger.Machine.ReplaceMixedSequence

/-! One complete public call with a linked search list, on either input. A represented state prepared for this input does not reinstall the directory. The same frame can be used for the next legal request in its domain. -/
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

variable {c : Request} {w : Mounted f I}

theorem replace (h : f.Suitable R) (ready : w.Ready) (side : w.side=c.side)
    (old : Domain R I) (legal : LegalReplace I c.side c.pivot c.fresh)
    (new_ : Domain R (c.apply I)) :
    ∃out : CallResult (Mounted f (c.apply I)),
      Runs w c.side (w.loc.locate c.pivot) c.fresh out ∧ Post w c out ∧
      out.time+out.state.phi≤w.phi+Model.fee 125*(1+c.fresh.length+out.output.length) := by
  obtain ⟨out,run,ok⟩ := call h ready old legal new_
  have price := ok.work
  rw [change,ite_eq_left side.symm,Nat.mul_zero,Nat.add_zero] at price
  refine ⟨out,run,ok,?_⟩
  rw [ok.ordered,List.length_map]
  exact price

structure Completed (f : Rim.Frame) (I : Inputs) (c : Request)
    (old : CallResult (Home f I c.side)) (out : CallResult (Mounted f (c.apply I))) : Prop where
  domain : f.Suitable (I.points∪(c.apply I).points)
  build : Create f I c.side old
  created : Created f I c.side old
  pivot : old.state.loc.deref (old.state.loc.locate c.pivot)=some c.pivot
  execute : Runs (mount old) c.side (old.state.loc.locate c.pivot) c.fresh out
  post : Post (mount old) c out
  work : out.time+out.state.phi≤old.state.phi 125+Model.fee 125*(1+c.fresh.length+out.output.length)

theorem one_call (initial : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    ∃f old out,Completed f I ⟨d,p,L⟩ old out := by
  let R := I.points∪(J).points
  obtain ⟨f,h⟩ := Rim.Frame.choose R
  have before : Domain R I := ⟨Finset.subset_union_left,initial,gp,ex⟩
  have after : Domain R (J) := ⟨Finset.subset_union_right,legal.result,gp',ex'⟩
  obtain ⟨old,run,ok⟩ := create d h before
  obtain ⟨out,exec,post,cost⟩ := replace (w:=mount old) (c:=⟨d,p,L⟩) h ok.valid rfl before legal after
  exact ⟨f,old,out,h,run,ok,ok.locators p legal.exposed,exec,post,cost⟩

end Mixed
end Extended

end DCH.Merger.Physical.PaperReplace
