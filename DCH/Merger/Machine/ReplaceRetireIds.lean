module

public import DCH.Merger.Machine.ReplaceRetireIndex

/-! Exactly one face per reissued crossing and three private records per lost crossing are placed on the release list. -/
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

def returning (I : Inputs) (after : List Point) :=
  after.filter (fun q => decide (finiteTag q∈finiteTags I))

def oldFaces (I : Inputs) (faces : Point→EndRow) (after : List Point) :=
  (returning I after).map (fun q => (faces q).addr)

def oldTriples (owners : Point→OwnerPair) (faces : Point→EndRow) (before : List Point) :=
  before.flatMap (fun q => three (bundle owners faces q))

theorem Revision.reissued (rev : transition) (fields : indexed) (m : q∈after) :
    retiredBy index (installAt newOwners newFaces q)=
      if seen q then [(faces q).addr] else [] := by
  have now := rev.current _ m
  by_cases old : seen q
  · simp only [retiredBy,installAt,rev.owners _ old now,fields.fetch _ old,bundle,old,↓reduceIte]
  have blank : index (newOwners q).publicId=none := by
    by_contra bound
    obtain ⟨p,seen_,id⟩ := fields.domain _ bound
    exact old ((rev.apart _ now _ seen_ id).symm ▸ seen_)
  simp only [retiredBy,installAt,blank,old,↓reduceIte]

theorem Revision.face_ids (rev : transition) (fields : indexed) :
    (after.map (installAt newOwners newFaces)).flatMap (retiredBy index) = oldFaces I faces after := by
  suffices ∀xs : List Point,(∀q∈xs,q∈after) →
      (xs.map (installAt newOwners newFaces)).flatMap (retiredBy index)=oldFaces I faces xs from
    this after fun _ => id
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons q qs ih =>
    intro sub
    rw [List.map_cons,List.flatMap_cons,rev.reissued fields (sub _ List.mem_cons_self),
      ih (fun _ m => sub _ (.tail _ m))]
    by_cases old : seen q <;> simp [oldFaces,returning,old]

theorem Revision.triples (rev : transition) (fields : indexed) :
    (before.map (removeAt owners)).flatMap (retiredBy index)=oldTriples owners faces before := by
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro q m
  have old := ((rev.previous _).mp m).1
  simp [retiredBy,removeAt,fields.fetch _ old]

theorem Revision.ids (rev : transition) (fields : indexed) (labels : labeled) :
    releases index lost issued=oldFaces I faces after++oldTriples owners faces before := by
  rw [releases,labels.actions,edits,List.flatMap_append,rev.face_ids fields,rev.triples fields]

end Reclaim

end DCH.Merger.Physical.PaperReplace
