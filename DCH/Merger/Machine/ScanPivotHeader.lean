module

public import DCH.Merger.Machine.ScanPivotLinked
public import DCH.Splitter.ProbeHeader
import Mathlib.Tactic

/-! Reuse the two endpoint fingers of an open splitter. Closing next to an equality installs just the two sentinel pairs. All later reads at this site, including the pivot label, are obtained from the one-record header. -/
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



open OracleArray.ProbeTree

variable {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}
  {ptr : Root S} {ref : PhaseRef}

def boundary (p q : End) := p.redExit=none ∨ q.blueExit=none

def front (r : Router) (sl : Slice (SiteInput S)) :=
  let row := tagged sl (labels r (.fresh sl))
  header (.low : Candidate S) .high (row 1) (row sl.size)

theorem front_spec (r : Router) (s : PayloadState S) (start : s.state=State.start s.old) :
    front r s.rows=(resident s.rows (labels r s) s.state).header := by
  rw [resident,start,header_start]
  have lo : tagged s.rows (labels r s) 0=.low := by simp [tagged]
  have hi : tagged s.rows (labels r s) (s.rows.size+1)=.high := by simp [tagged]
  rw [lo,hi]
  rfl

/-- The compressed representation is used only at a guard with one
missing color, which can be recognized from the two boundary tags. -/
def Held (r : Router) (p q : End) (s : PayloadState S) (ptr : Root S) :=
  Stored r s ptr ∨ boundary p q ∧ s.state=State.start s.old ∧ ptr=front r s.rows

theorem Held.space (h : Held route p q s ptr) : ptr.cells≤s.rows.size+1 := by
  rcases h with full|⟨_,start,rfl⟩
  · exact full.space
  · rw [front_spec route s start]
    exact (Node.header_space _).trans (by omega)

theorem Held.hit (h : Held route p q s ptr) (a : PayloadPivot f) :
    Tested ptr p.redExit q.blueExit f.answer.2
      (.found (.real a.row (labels route s (a.rank+1)))) := by
  apply tested
  rcases h with full|⟨one,start,rfl⟩
  · exact full.accept a
  · have old := Stored.accept (route:=route) (s:=s) rfl a
    have rounds := f.open_rounds start one
    rw [rounds] at old ⊢
    rw [front_spec route s start]
    exact header_query (α:=Candidate S) (x:=.found (.real a.row (labels route s (a.rank+1)))) (by simp) old

theorem Held.selection (h : Held route p q s ptr) (a : PayloadPivot f)
    (found : Returned route f ref) :
    Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row (some ref))) := by
  have hit := h.hit a
  simpa only [labels,Nat.add_sub_cancel,found.index a] using hit

theorem Held.suspend (h : Held route p q s ptr) (a : PayloadPause f) :
    ∃next,Tested ptr p.redExit q.blueExit f.answer.2 (.pause next) ∧ Held route p q a.saved next := by
  rcases h with full|⟨one,start,rfl⟩
  · obtain ⟨next,go,saved,_⟩ := full.suspend a
    exact ⟨next,tested go,.inl saved⟩
  · have rounds := f.open_rounds start one
    obtain ⟨next,go,saved,_⟩ := Stored.suspend (route:=route) (s:=s) rfl a
    rw [rounds] at go ⊢
    have fresh : a.saved.state=State.start a.saved.old := by
      apply start_of_moves
      have fee := s.rows.query_charge s.state f.change (fun v => v.test p.redExit q.blueExit) f.bits
      have witness := a.observed
      unfold PayloadQuery.answer at witness rounds
      dsimp only at fee
      rw [witness] at fee
      dsimp only at fee
      have zero : s.state.moves=0 := by rw [start];rfl
      change a.later.moves=0
      omega
    refine ⟨next.header,tested ?_,.inr ⟨one,fresh,?_⟩⟩
    · rw [front_spec route s start]
      exact header_query (x:=.pause next) (by simp) go
    · rw [saved,front_spec route a.saved fresh]

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
