module

public import DCH.Merger.Machine.ReplaceRetireFace

/-! A finite event carries pointers to its two directional owner cells and its current face. Gather a release list while the lost-event queue and the crossing outputs are still available. Each visited event supplies a direct pointer to the record to update. -/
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

abbrev Bundle := OwnerPair × ℕ
abbrev FieldsAt := ℕ → Option Bundle
abbrev Change := ℕ × Option Bundle

def bundle (owners : Point→OwnerPair) (faces : Point→EndRow) (q : Point) : Bundle :=
  (owners q,(faces q).addr)

structure Indexed (I : Inputs) (owners : Point→OwnerPair) (faces : Point→EndRow)
    (index : FieldsAt) : Prop where
  fetch : ∀q,finiteTag q∈finiteTags I → index (owners q).publicId=some (bundle owners faces q)
  domain : ∀i,index i≠none → ∃q,finiteTag q∈finiteTags I ∧ i=(owners q).publicId

def three (b : Bundle) := [b.2,b.1.first,b.1.second]

def retiredBy (index : FieldsAt) (change : Change) : List ℕ :=
  match index change.1,change.2 with
  | none,_ => []
  | some b,none => three b
  | some b,some _ => [b.2]

def refresh (index : FieldsAt) : List Change → FieldsAt
  | [] => index
  | c::cs => Function.update (refresh index cs) c.1 c.2

/-- The two input streams are already traversed during execution. Charge separately
for copying their addresses and the saved owner and face pointers into the work list. -/
def logChanges (lost : List Row) (issued : List Bundle) : TimeM ℕ (List Change) := do
  TimeM.tick (7*lost.length+12*issued.length+2)
  pure ((issued.map fun b => (b.1.publicId,some b))++(lost.map fun r => (r.1,none)))

/-- Read the original event fields before writing the new fields.
Each step queues at most three pointers. Its allowance includes one link
read, the four event fields, stack operations and creation of the queue links. -/
def sweep (index : FieldsAt) : List Change → TimeM ℕ (FieldsAt × List ℕ)
  | [] => do
    TimeM.tick 1
    pure (index,[])
  | c::cs => do
    TimeM.tick 32
    let dead := retiredBy index c
    let out ← sweep index cs
    pure (Function.update out.1 c.1 c.2,dead++out.2)

theorem sweep_spec (index : FieldsAt) (cs : List Change) :
    (sweep index cs).ret=(refresh index cs,cs.flatMap (retiredBy index)) ∧
    (sweep index cs).time=32*cs.length+1 := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [sweep,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_pure,
      ih.1,ih.2,List.length_cons,List.flatMap_cons,refresh]
    exact ⟨trivial,by omega⟩

def updates (lost : List Row) (issued : List Bundle) := (logChanges lost issued).ret
def releases (index : FieldsAt) (lost : List Row) (issued : List Bundle) :=
  (updates lost issued).flatMap (retiredBy index)

def prepare (index : FieldsAt) (lost : List Row) (issued : List Bundle) :=
  logChanges lost issued >>= sweep index

theorem prepare_spec (index : FieldsAt) (lost : List Row) (issued : List Bundle) :
    (prepare index lost issued).ret=(refresh index (updates lost issued),releases index lost issued) ∧
    (prepare index lost issued).time=39*lost.length+44*issued.length+3 := by
  simp only [prepare,TimeM.ret_bind,TimeM.time_bind,updates,releases,sweep_spec]
  simp only [logChanges,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_pure,
    List.length_map,List.length_append]
  exact ⟨trivial,by omega⟩

/-- One link read, a release of the indicated record, a release of
the temporary work cell and a loop branch. -/
def drain (h : Storage) : List ℕ → TimeM ℕ Storage
  | [] => do
    TimeM.tick 1
    pure h
  | i::is => do
    TimeM.tick 4
    drain (h.erase i) is

theorem drain_spec (h : Storage) (ids : List ℕ) :
    (drain h ids).ret=eraseAll h ids ∧ (drain h ids).time=4*ids.length+1 := by
  induction ids generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ids ih =>
    simp only [drain,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,(ih (h.erase i)).1,
      (ih (h.erase i)).2,List.length_cons]
    exact ⟨rfl,by omega⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
