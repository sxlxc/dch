module

public import DCH.Merger.Machine.ReplaceRetireChanges

/-! The updated fields have exactly the new event domain, including events on both untouched wings of a window. -/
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

theorem Revision.miss (rev : transition) (fields : indexed) (m : live q) (off : q∉after) :
    refresh index cs (newOwners q).publicId=some (curr_ q) := by
  have skip : ∀w∈cs,(newOwners q).publicId≠w.1 := by
    intro w hit id
    rcases List.mem_append.mp hit with left|right
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp left
      have eq := rev.unique _ m _ (rev.current _ mp) id
      exact off (eq.symm ▸ mp)
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp right
    obtain ⟨seen_,gone⟩ := (rev.previous _).mp mp
    exact gone (rev.apart _ m _ seen_ id ▸ m)
  obtain ⟨seen_,eq⟩ := rev.outside _ m off
  rw [refresh_kept skip,rev.owners _ seen_ m,fields.fetch _ seen_]
  unfold bundle
  rw [eq,rev.owners _ seen_ m]

theorem Revision.domain (rev : transition) (fields : indexed) (m : refresh index cs i≠none) :
    ∃q,live q ∧ i=(newOwners q).publicId := by
  by_contra no
  have noIssued (p) (hit : p∈after) : i≠(newOwners p).publicId :=
    fun eq => no ⟨p,rev.current _ hit,eq⟩
  have noLost (p) (hit : p∈before) : i≠(owners p).publicId := by
    rintro rfl
    apply m
    refine refresh_hit (List.mem_append_right _ (List.mem_map_of_mem (f:=removeAt owners) hit)) ?_ _
    intro w mw id
    rcases List.mem_append.mp mw with left|right
    · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp left
      exact (noIssued u mem id).elim
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    rfl
  have skip : ∀w∈cs,i≠w.1 := by
    intro w hit
    rcases List.mem_append.mp hit with left|right
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp left
      exact noIssued p mp
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp right
    exact noLost p mp
  rw [refresh_kept skip] at m
  obtain ⟨p,seen_,id⟩ := fields.domain _ m
  by_cases live_ : live p
  · exact no ⟨p,live_,by rw [rev.owners p seen_ live_];exact id⟩
  exact noLost _ ((rev.previous p).mpr ⟨seen_,live_⟩) id

theorem Revision.renew (rev : transition) (fields : indexed) (labels : labeled) :
    Indexed K newOwners newFaces (prepare index lost issued).ret.1 := by
  rw [(prepare_spec ..).1,labels.actions]
  refine ⟨?_,fun _ m => rev.domain fields m⟩
  intro q m
  by_cases hit : q∈after
  · exact rev.hit hit index
  exact rev.miss fields m hit

end Reclaim

end DCH.Merger.Physical.PaperReplace
