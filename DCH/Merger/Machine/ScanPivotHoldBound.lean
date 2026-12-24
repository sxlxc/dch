module

public import DCH.Merger.Machine.ScanPivotSeedBuild
import Mathlib.Tactic

/-! The extra credit of any represented ledger is linear in the existing archive volume. This bounds the transient space even when a single linked scan spends stored potential. -/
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

variable {slot : SearchSlot} {n : ℕ}

theorem receipt_bound (arc : Archived table p q)
    (x : Receipt table L (p.point,q.point,numericToken arc.saved,signal p,signal q) n) :
    n≤18000*(ArchiveSpace.storedRows arc.cell+1) := by
  have rows : ArchiveSpace.storedRows arc.cell=arc.saved.rows.size := by cases p <;> cases q <;> rfl
  rw [rows]
  rcases x.take arc.frame arc.valid.1 arc.valid.2.1.1.le with ⟨task,_,rfl⟩|⟨_,_,rfl⟩
  · have := state_moves_bound arc.saved.state
    exact (cap task).trans (by omega)
  · exact Nat.zero_le _

theorem book_bound (sites : Sites table p q) (held : Book table L sites.slots n) :
    n≤18000*(sites.records.length+ArchiveSpace.forwardRows sites) := by
  induction sites generalizing n with
  | done =>
    cases held
    exact Nat.zero_le _
  | step c tail ih =>
    rw [Sites.records,List.length_cons,ArchiveSpace.forwardRows]
    cases c with
    | reverse =>
      have := ih held
      omega
    | forward u v arc =>
      cases held with
      | cons head_ rest =>
        have row := receipt_bound arc head_
        have more := ih rest
        rw [ArchiveSpace.rows]
        omega

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
