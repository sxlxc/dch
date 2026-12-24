module

public import DCH.Merger.Machine.ReplaceTieShape

import Mathlib.Tactic

/-! Renew the stored labels on the actual cells of a completed internal replacement. A retained cell still has the same base. All writes are confined to the loaded packet. -/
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


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

variable {b0 b1 : Core f} {out : CallResult (Core f)} {raw : CallResult (Bordered.State f)}
local notation "home_" => Tie.Coding.paint C H I
local notation "new_" => Tie.Coding.paint C K Y
local notation "stock_" => Tie.Coding.domain C

local notation "code_" => Tie.Coding.top C I H p
local notation "tags_" => List.map (Tie.Coding.send C) ms

theorem Shape.transfer (form : Shape C I H d p ms Y K)
    (old : Stored C b0 I H loc) (done : Bordered.rep z new_ next)
    (receipt : b0.raw.base.update z.base home_ d code_ (b0.raw.packet d tags_)) :
    let action := stampPacket b0.raw d b0.fields tags_ ms
    Stored C ⟨z,action.ret⟩ Y K next ∧ action.time≤31*ms.length+3 := by
  obtain ⟨stamp_,cost⟩ := stampPacket_spec (C:=C) (ms:=ms) b0.fields d _ _ rfl receipt.2
  refine ⟨⟨done,?_⟩,cost⟩
  intro a ma
  dsimp only
  rw [stamp_]
  have equal (b : Tie.Mark) (mb : b∈ms) : place C z b=address C z d b := by
    rw [place,(form.rows b mb).2]
  have unique (b : Tie.Mark) (mb : b∈ms) (eq : place C z a=address C z d b) : a=b :=
    places form.now done ma (form.rows b mb).1 (eq.trans (equal b mb).symm)
  by_cases mem : a∈ms
  · rw [equal a mem]
    exact at_write mem (fun _ h e => unique _ h ((equal a mem).trans e))
  obtain ⟨prior,stays⟩ := form.untouched ma mem
  have preserved : place C z a=place C b0.raw a := receipt.1 _ _ (marked prior C) stays
  have away (b : Tie.Mark) (mb : b∈ms) (eq : place C z a=address C z d b) : False :=
    mem ((unique b mb eq).symm ▸ mb)
  rw [keep_write away,preserved]
  exact old.tags _ prior

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
