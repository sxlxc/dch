module

public import DCH.Merger.Machine.ScanPivotPaidStream
import Mathlib.Tactic

/-! A leaf payload carries its actual stable locator. Changing the entry routing guards or replacing a point of the opposite chain requires no update to these fields. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value



namespace Shared
open OracleArray.ProbeTree.Interval
local notation "IAnswer" => OracleArray.ProbeTree.Interval.Answer
local notation "ask" => OracleArray.ProbeTree.Interval.query
variable {ι : Type} {t : FingerTree.Links ι ℕ} {L : FingerTree.Layout t}
  {sl : Slice (SiteInput S)} {p q : SiteEnd S T G} {s : PayloadState S}
  {load : ι → Candidate S} {f : PayloadQuery s p q}


namespace Incremental
open OracleArray.ProbeTree.Replay
open Exact

open FingerTree

def stored (table : CandidateTable S) (loc : Point → ℕ) (u : Bulk.Address (table.data.size+1)) :
    Candidate S :=
  if h : u.start<table.data.size then
    .real table.data[u.start] (some (selectedRef (loc table.data[u.start].p)))
  else .high

theorem stored_eq {loc : Point → ℕ} (slots : route.slots=(UpperChain S).toArray.map loc) :
    stored table loc=payload route table.data := by
  funext u
  unfold stored payload
  split
  · rename_i h
    have idx := h.trans_eq table.size
    simp [Router.choose,slots,table.point,idx]
  · rfl

theorem stored_resident {loc : Point → ℕ}
    (slots : route.slots=(UpperChain S).toArray.map loc) :
    Resident table route (baseLayout table.data.size) (stored table loc) := by
  rw [stored_eq slots]
  exact resident table route

theorem stored_equal {loc loc' : Point → ℕ} (same : ∀q∈S,loc' q=loc q) :
    stored table loc'=stored table loc := by
  funext u
  unfold stored
  split
  · rw [same _ (upperVertices_subset _ table.data[u.start].ray.vertex)]
  · rfl

abbrev Slots (table : CandidateTable S) (slots : List SearchSlot) :=
  Book table (baseLayout table.data.size) slots

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
