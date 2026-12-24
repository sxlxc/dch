module

public import DCH.Merger.Machine.ScanPivotBalanced
public import DCH.Splitter.ProbeCreate
import Mathlib.Tactic

/-! A linked candidate stream can build a fresh splitter in linear time. The application supplies the references in candidate order. Each subsequent linked query consumes at most four color tests per paid search round. -/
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

abbrev Root (S : Finset Point) := ProbeTree.Node (Candidate S)

/-- Rows are supplied in splitter order. No ordering search is part of
the build. A fresh child requires a new build unless its links are reused. -/
def Assemble (route : Router) (s : PayloadState S) (ptr : Root S) (k : ℕ) : Prop :=
  Build .low .high (input s.rows (labels route s)) ptr k

def prepare (sl : Slice (SiteInput S)) := 72*(sl.size+1)+2

theorem assemble (route : Router) (sl : Slice (SiteInput S)) :
    ∃ptr k,Assemble route (.fresh sl) ptr k ∧ Stored route (.fresh sl) ptr ∧ k≤prepare sl := by
  obtain ⟨k,run,bound⟩ := ProbeTree.create sl (labels route (.fresh sl))
  exact ⟨_,k,run,rfl,bound⟩

theorem assemble_fingers (route : Router) (sl : Slice (SiteInput S))
    {tips : ℕ → Option (Finger (SiteInput S))} {credit : ℕ} (ready : Backed sl tips credit) :
    ∃ptr k,Build .low .high (input sl (fun i => (labels route (.fresh sl) i,tips i))) ptr k ∧
      Connected route (.fresh sl) ptr credit ∧ k≤prepare sl := by
  obtain ⟨k,run,bound⟩ := ProbeTree.create sl (fun i => (labels route (.fresh sl) i,tips i))
  exact ⟨_,k,run,⟨tips,ready,rfl⟩,bound⟩

variable {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}
  {ptr : Root S}

def Tested (ptr : Root S) (red blue : Option Point) (clock : ℕ)
    (out : ProbeTree.Answer (Candidate S)) : Prop :=
  query ptr red blue=(out,clock) ∧
    tests (ProbeTree.Item.inspect (fun v => v.test red blue)) ptr≤4*clock

theorem tested {red blue : Option Point} {clock : ℕ} {out : ProbeTree.Answer (Candidate S)}
    (exec : query ptr red blue=(out,clock)) : Tested ptr red blue clock out := by
  have bound := tests_le (ProbeTree.Item.inspect (fun v => v.test red blue)) ptr
  unfold query at exec
  rw [exec] at bound
  exact ⟨exec,bound⟩

theorem Stored.selection (held : Stored route s ptr) (a : PayloadPivot f) {ref : PhaseRef}
    (found : Returned route f ref) :
    Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row (some ref))) :=
  tested ((held.returned a).mp found)

theorem Stored.inversion (held : Stored route s ptr) (a : PayloadPivot f) :
    ∃tag,Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row tag)) :=
  ⟨_,tested (held.accept a)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
