module

public import DCH.Merger.Machine.ReplaceRetirePlan

/-! Give logical labels to the actual pointer streams. The comparison and retirement programs work on public addresses, with point labels used only for verification. -/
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

structure Revision (I K : Inputs) (owners : Point→OwnerPair) (faces : Point→EndRow)
    (newOwners : Point→OwnerPair) (newFaces : Point→EndRow)
    (before after : List Point) : Prop where
  unique : ∀p,finiteTag p∈finiteTags K → ∀q,finiteTag q∈finiteTags K →
    (newOwners p).publicId=(newOwners q).publicId → p=q
  apart : ∀p,finiteTag p∈finiteTags K → ∀q,finiteTag q∈finiteTags I →
    (newOwners p).publicId=(owners q).publicId → p=q
  previous : ∀q,q∈before ↔ finiteTag q∈finiteTags I ∧ finiteTag q∉finiteTags K
  current : ∀q∈after,finiteTag q∈finiteTags K
  owners : ∀q,finiteTag q∈finiteTags I → finiteTag q∈finiteTags K → newOwners q=owners q
  outside : ∀q,finiteTag q∈finiteTags K → q∉after →
    finiteTag q∈finiteTags I ∧ newFaces q=faces q
  oldOnce : before.Nodup
  newOnce : after.Nodup

def removeAt (owners : Point→OwnerPair) (q : Point) : Change := ((owners q).publicId,none)

def installAt (newOwners : Point→OwnerPair) (newFaces : Point→EndRow) (q : Point) : Change :=
  ((newOwners q).publicId,some (bundle newOwners newFaces q))

def edits (owners newOwners : Point→OwnerPair) (newFaces : Point→EndRow) (before after : List Point) :=
  after.map (installAt newOwners newFaces)++before.map (removeAt owners)

structure Labels (owners newOwners : Point→OwnerPair) (newFaces : Point→EndRow)
    (before after : List Point) (lost : List Row) (issued : List Bundle) : Prop where
  old : lost.map Prod.fst=before.map fun q => (owners q).publicId
  fresh : issued=after.map (bundle newOwners newFaces)

local notation "transition" => Revision I K owners faces newOwners newFaces before after
local notation "labeled" => Labels owners newOwners newFaces before after lost issued
local notation "cs" => edits owners newOwners newFaces before after

theorem Labels.actions (labels : labeled) : updates lost issued=cs := by
  change (issued.map fun b => (b.1.publicId,some b))++(lost.map fun r => (r.1,none))=_
  have remove := congrArg (List.map (fun i => ((i,none) : Change))) labels.old
  rw [labels.fresh,edits]
  simp only [List.map_map,Function.comp_def] at remove ⊢
  rw [remove]
  rfl

theorem refresh_kept {xs : List Change} (off : ∀v∈xs,i≠v.1) (index : FieldsAt) :
    refresh index xs i=index i := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [refresh,Function.update_of_ne (off _ List.mem_cons_self)]
    exact ih (fun _ m => off _ (.tail _ m))

theorem refresh_hit {xs : List Change} {v : Option Bundle} (mem : (i,v)∈xs)
    (same : ∀w∈xs,i=w.1 → w.2=v) (index : FieldsAt) :
    refresh index xs i=v := by
  induction xs with
  | nil => cases mem
  | cons w ws ih =>
    rw [refresh]
    by_cases id : i=w.1
    · rw [id,Function.update_self]
      exact same _ List.mem_cons_self id
    rw [Function.update_of_ne id]
    exact ih ((List.mem_cons.mp mem).resolve_left (fun h => id (congrArg Prod.fst h)))
      (fun _ m => same _ (.tail _ m))

theorem Revision.hit (rev : transition) (m : q∈after) (index : FieldsAt) :
    refresh index cs (newOwners q).publicId=some (curr_ q) := by
  apply refresh_hit (List.mem_append_left _ (List.mem_map_of_mem (f:=installAt newOwners newFaces) m))
  intro w hit id
  rcases List.mem_append.mp hit with left|right
  · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp left
    have same := rev.unique q (rev.current _ m) p (rev.current _ mp) id
    subst p
    rfl
  · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp right
    obtain ⟨seen_,gone⟩ := (rev.previous _).mp mp
    have same := rev.apart q (rev.current _ m) p seen_ id
    exact (gone (same ▸ rev.current _ m)).elim

end Reclaim

end DCH.Merger.Physical.PaperReplace
