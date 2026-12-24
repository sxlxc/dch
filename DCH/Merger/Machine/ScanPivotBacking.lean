module

public import DCH.Merger.Machine.ScanPivotReady
public import DCH.FingerTree.SearchBuild
import Mathlib.Tactic

/-! A concrete static backing representation for arbitrary candidate slices, including empty ones. This theorem concerns the resident index. It does not include a heap-construction trace. -/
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


namespace Exact
open OracleArray.ProbeTree.Replay


open FingerTree

def baseLayout (n : ℕ) := Bulk.layout (n+1) (Nat.succ_pos _)

def leaf (n j : ℕ) (bound : j<n+1) := SplitterTree.bulkLeaf (n:=n+1) ⟨j,bound⟩

theorem start_leaf (n j : ℕ) (h : j<n+1) :
    (baseLayout n).start (leaf n j h)=j := by
  change (leaf n j h).start=j
  simp [leaf,SplitterTree.bulkLeaf,Bulk.Address.start]

theorem stop_leaf (n j : ℕ) (h : j<n+1) :
    (baseLayout n).stop (leaf n j h)=j+1 := by
  rw [(baseLayout n).leafWidth _ rfl,start_leaf]

def separators (n : ℕ) : ProbeTree.Interval.Ports (baseLayout n) where
  first u := leaf n u.start (u.ends.1.trans_le u.ends.2)
  last u := leaf n (u.stop-1) (by have := u.ends;omega)
  firstLevel _ := rfl
  lastLevel _ := rfl
  firstRank _ := start_leaf ..
  lastRank u := (stop_leaf ..).trans (by change u.stop-1+1=u.stop;have := u.ends;omega)

theorem ranked (n : ℕ) : Ranked (baseLayout n) := by
  refine ⟨fun _ => rfl,fun u => ?_⟩
  change u.stop-1+1=u.stop
  have := u.ends
  omega

/-- The extra leaf makes the index nonempty even with zero candidates. -/
def payload (r : Router) (xs : Array (SiteInput S)) (u : Bulk.Address (xs.size+1)) : Candidate S :=
  if h : u.start<xs.size then .real xs[u.start] (r.choose u.start) else .high

theorem indexed (r : Router) (sl : Slice (SiteInput S)) :
    Indexed r (baseLayout sl.data.size) (payload r sl.data) sl := by
  intro u _ i hi rank
  change u.start=sl.first+i at rank
  have stop : u.start<sl.data.size := by
    have := sl.bound
    unfold Slice.size at hi
    omega
  simp [payload,rank,Slice.get,show sl.first+i<sl.data.size by omega]

def anchors (sl : Slice (SiteInput S)) : Open (baseLayout sl.data.size) sl := by
  by_cases ne : sl.first<sl.past
  · have bound := sl.bound
    let v : Window (baseLayout sl.data.size) sl := ⟨ne,bound.trans (Nat.le_succ _)⟩
    let f := leaf sl.data.size sl.first (by omega)
    let g := leaf sl.data.size (sl.past-1) (by omega)
    exact .live v ⟨f,g,rfl,rfl,start_leaf ..,(stop_leaf ..).trans
      (by change sl.past-1+1=sl.past;omega)⟩
  · exact .empty (by unfold Slice.size;omega)

theorem linear (n : ℕ) :
    Fintype.card (Bulk.Address (n+1))≤2*(n+1) := SearchMachine.records_le _

variable {es : List (PhaseEvent S T G)} {left right : PhaseRef}
  {out : List SourcePacket} {time : ℕ}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {bands : List (StoredBand S T G)}

theorem resident_run
    {log : RecordedEvents W p q (.fresh sl) es} {rows : SliceRows p.point q.point sl}
    {frame : CandidateFrame table p.point q.point sl}
    (original : treeRun route sta mov log rows frame inner outer left right bands out time) :
    ∃work after,Linked route sta mov log rows frame inner outer (separators sl.data.size)
        (payload route sl.data) (anchors sl).start left right bands out work after ∧
      Ready route (baseLayout sl.data.size) (payload route sl.data) bands after ∧
      work+after≤banked sl.size+151*time := by
  obtain ⟨work,after,ran,paid⟩ :=
    opened original (ranked _) (separators _) (indexed route sl) (anchors sl)
  exact ⟨work,after,ran,ran.ready,paid⟩

end Exact
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
