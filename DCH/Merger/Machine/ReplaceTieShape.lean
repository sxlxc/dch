module

public import DCH.Merger.Machine.ReplaceTieBuild

import Mathlib.Tactic

/-! Geometry of one internal splice, shared by the priority change and the patch. The old and new labels explain every cell without a search for a coordinate. -/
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

structure Shape (C : Tie.Coding R) (I : Inputs) (H : Finset Point) (d : Bool) (p : Point)
    (ms : List Tie.Mark) (Y : Inputs) (K : Finset Point) : Prop where
  old : Allowed R I
  now : Allowed R Y
  legal : LegalReplace (C.paint H I) d (C.top I H p) (ms.map C.send)
  effect : (C.paint H I).replace d (C.top I H p) (ms.map C.send)=C.paint K Y
  removed : C.top I H p∉ms.map C.send
  rows : ∀a∈ms,a∈marks Y K ∧ a.side=d

theorem recover (C : Tie.Coding R) (ok : Allowed R I) (one : a∈pool R)
    (m : C.send a∈(C.paint H I).points) : a∈marks I H := by
  rw [C.all] at m
  obtain ⟨b,mb,same⟩ := Finset.mem_image.mp m
  exact C.injective (within H ok.subset mb) one same ▸ mb

theorem Shape.untouched (form : Shape C I H d p ms Y K) (m : a∈marks Y K) (absent : a∉ms) :
    a∈marks I H ∧ (a.side≠d ∨ C.send a≠code_) := by
  have own := marked m C
  rw [←form.effect] at own
  have prior := form.old.domain C H
  by_cases side : a.side=d
  · rw [side] at own
    have old : C.send a∈(home_).side d := by
      rw [Solo.side_after] at own
      rcases splice_mem_source _ _ _ own with prev|fresh
      · exact prev
      obtain ⟨b,mb,eq⟩ := List.mem_map.mp fresh
      have pool_ := within K form.now.subset
      exact False.elim (absent (C.injective (pool_ (form.rows b mb).1) (pool_ m) eq ▸ mb))
    refine ⟨recover C form.old (within K form.now.subset m) (side_in old),.inr ?_⟩
    intro eq
    exact Tie.erased prior.legal form.legal form.removed (eq ▸ own)
  · have other : a.side=(!d) := by revert side;generalize a.side=g;cases g <;> cases d <;> decide
    rw [other,Solo.other_after] at own
    exact ⟨recover C form.old (within K form.now.subset m) (side_in own),.inl side⟩

theorem Shape.volume (form : Shape C I H d p ms Y K) :
    Y.left.length+Y.right.length≤I.left.length+I.right.length+ms.length := by
  obtain ⟨xs,ys,cut⟩ := Tie.split (form.old.domain C H).legal form.legal form.removed
  have size := congrArg List.length cut.after
  have old := congrArg List.length cut.old
  have other := congrArg List.length (Solo.other_after home_ d code_ tags_)
  rw [form.effect] at size other
  cases d <;> simp [Tie.Coding.paint,Inputs.side] at size old other <;> omega

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
