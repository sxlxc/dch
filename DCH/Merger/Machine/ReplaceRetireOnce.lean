module

public import DCH.Merger.Machine.ReplaceRetireIds

/-! No address is released twice. The data invariant separates each face from the owner pair and distinguishes all three records across different crossings. -/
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

structure Distinct (I : Inputs) (owners : Point→OwnerPair) (faces : Point→EndRow) : Prop where
  within : ∀q,finiteTag q∈finiteTags I → (three (bundle owners faces q)).Nodup
  separate : ∀p,finiteTag p∈finiteTags I → ∀q,finiteTag q∈finiteTags I →
    ∀i,i∈three (bundle owners faces p) → i∈three (bundle owners faces q) → p=q

theorem mem_returning :
    q∈returning I after ↔ q∈after ∧ seen q := by simp [returning]

theorem Revision.once (rev : transition) (fields : indexed) (labels : labeled)
    (sep : Distinct I owners faces) : (releases index lost issued).Nodup := by
  rw [rev.ids fields labels,List.nodup_append']
  have prev (p) (m : p∈before) := ((rev.previous p).mp m).1
  have next (q) (m : q∈returning I after) := (mem_returning.mp m).2
  have face (p) : (faces p).addr∈three (prev_ p) := List.mem_cons_self
  refine ⟨?_,?_,?_⟩
  · apply (List.nodup_map_iff_inj_on (rev.newOnce.filter _)).mpr
    intro p mp q mq eq
    exact sep.separate p (next _ mp) q (next _ mq) _ (face p)
      (show (faces p).addr∈three (prev_ q) from eq.symm ▸ face q)
  · apply List.nodup_flatMap.mpr
    refine ⟨fun p m => sep.within p (prev _ m),?_⟩
    apply List.Pairwise.imp_of_mem _ rev.oldOnce
    intro p q mp mq ne i x y
    exact ne (sep.separate p (prev _ mp) q (prev _ mq) i x y)
  · intro i a b
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp a
    obtain ⟨q,mq,hit⟩ := List.mem_flatMap.mp b
    have eq := sep.separate p (next _ mp) q (prev _ mq) _ (face p) hit
    exact ((rev.previous q).mp mq).2 (eq ▸ rev.current _ (mem_returning.mp mp).1)

theorem Revision.classify (rev : transition) (fields : indexed) (labels : labeled)
    (m : i∈releases index lost issued) :
    (∃q,seen q ∧ q∈after ∧ i=(faces q).addr) ∨
    (∃q,seen q ∧ ¬live q ∧ i∈three (prev_ q)) := by
  rw [rev.ids fields labels] at m
  rcases List.mem_append.mp m with a|b
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp a
    exact .inl ⟨q,(mem_returning.mp mq).2,(mem_returning.mp mq).1,rfl⟩
  obtain ⟨q,mq,hit⟩ := List.mem_flatMap.mp b
  obtain ⟨old,gone⟩ := (rev.previous q).mp mq
  exact .inr ⟨q,old,gone,hit⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
