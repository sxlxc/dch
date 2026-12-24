module

public import DCH.Merger.Machine.ReplaceRetireDistinct

/-! Exact work-list length in terms of the two local streams and the finite event delta. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Reclaim

variable {owners : Point→OwnerPair} {faces : Point→EndRow} {i j : ℕ} {q : Point}

variable {K : Inputs} {newOwners : Point→OwnerPair} {newFaces : Point→EndRow}
  {before after : List Point} {index : FieldsAt} {lost : List Row} {issued : List Bundle}
local notation "seen" p:max => finiteTag p∈finiteTags I
local notation "live" p:max => finiteTag p∈finiteTags K
local notation "prev_" => bundle owners faces
local notation "curr_" => bundle newOwners newFaces

local notation "transition" => Revision I K owners faces newOwners newFaces before after
local notation "labeled" => Labels owners newOwners newFaces before after lost issued
local notation "cs" => edits owners newOwners newFaces before after
local notation "indexed" => Indexed I owners faces index

theorem difference_size {xs : List Point} (nd : xs.Nodup)
    (spec : ∀p,p∈xs ↔ seen p ∧ ¬live p) :
    xs.length=(finiteTags I \ finiteTags K).card := by
  have all : (xs.map finiteTag).toFinset=finiteTags I \ finiteTags K := by
    ext z
    rw [List.mem_toFinset,List.mem_map,Finset.mem_sdiff]
    constructor
    · rintro ⟨p,m,rfl⟩
      exact (spec p).mp m
    rintro ⟨m,no⟩
    have same := same_tag m
    exact ⟨z.point,(spec _).mpr (by rw [same];exact ⟨m,no⟩),same⟩
  have tags := nd.map (f:=finiteTag) (fun _ _ eq => congrArg Tagged.point eq)
  rw [←all,List.toFinset_card_of_nodup tags,List.length_map]

theorem Revision.lost_length (rev : transition) :
    before.length=(finiteTags I \ finiteTags K).card :=
  difference_size rev.oldOnce rev.previous

theorem Revision.issued_length (rev : transition) :
    (returning I after).length+(finiteTags K \ finiteTags I).card=after.length := by
  let births := after.filter (fun q => decide (finiteTag q∉finiteTags I))
  have diff : births.length=(finiteTags K \ finiteTags I).card := by
    apply difference_size (rev.newOnce.filter _)
    intro q
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨m,no⟩ => ⟨rev.current q m,no⟩,fun ⟨m,no⟩ =>
      ⟨by_contra fun off => no (rev.outside _ m off).1,no⟩⟩
  rw [←diff]
  unfold births returning
  clear diff rev
  induction after with
  | nil => rfl
  | cons q qs ih => by_cases mem : seen q <;> simp [mem] at ih ⊢ <;> omega

theorem Revision.count (rev : transition) (fields : indexed) (labels : labeled) :
    (releases index lost issued).length+(finiteTags K \ finiteTags I).card=after.length+3*before.length := by
  have triple : (oldTriples owners faces before).length=3*before.length := by
    clear labels rev
    induction before with
    | nil => rfl
    | cons q qs ih =>
      simp only [oldTriples,List.flatMap_cons,List.length_append,three,List.length_nil,List.length_cons] at *
      omega
  rw [rev.ids fields labels,List.length_append,triple,oldFaces,List.length_map]
  have := rev.issued_length
  omega

theorem Labels.lengths (labels : labeled) :
    lost.length=before.length ∧ issued.length=after.length := by
  have one := congrArg List.length labels.old
  simp only [List.length_map] at one
  exact ⟨one,by rw [labels.fresh,List.length_map]⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
