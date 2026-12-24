module

public import DCH.Merger.Machine.ScanPivotEvents
import Mathlib.Tactic

/-! Retained probes for the exact timed scan in a Replace refinement. The child pointer layouts are built using forward streams and charged separately from the splitter search and publication clocks. -/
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



variable {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {out : List SourcePacket} {ptr : Root S} {time : ℕ}
  {rows : SliceRows p.point q.point s.rows}
  {frame : CandidateFrame table p.point q.point s.rows}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {bands : List (StoredBand S T G)}

/-- The same subdivision supplies both the edge replies and their cost.
The linked splitter returns the labels read by the actual chosen calls. -/
def Linked (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels)
    (log : RecordedEvents W p q s es) (rows : SliceRows p.point q.point s.rows)
    (frame : CandidateFrame table p.point q.point s.rows)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1)
    (outer : AlignedArray D p.point.1 q.point.1) (ptr : Root S)
    (left right : PhaseRef) (bands : List (StoredBand S T G)) (out : List SourcePacket)
    (time setup : ℕ) : Prop :=
  ∃split views rank credit,
    log.Output bands split ∧
    ArraySubdivision (upperChain_increasing U) outer es views rank credit ∧
    let direct := log.direct table rows frame inner
    let answers := inspectLog sta mov es (direct.emit []) views
    Events route log ptr left right answers.ret out split (48*es.length+8) setup ∧
    time=split+direct.work+rank+answers.time+(48*es.length+8)

theorem Tree.linked (run : Tree route sta mov log rows frame inner outer left right bands out time)
    (held : Stored route s ptr) :
    ∃setup,Linked route sta mov log rows frame inner outer ptr left right bands out time setup ∧
      setup≤overhead log := by
  obtain ⟨split,views,rank,credit,plan,layout,fired,fee⟩ := run
  obtain ⟨setup,complete,paid⟩ := perform held plan fired
  exact ⟨setup,⟨split,views,rank,credit,plan,layout,complete,fee⟩,paid⟩

theorem linked_run
    (run : treeRun route sta mov log rows frame inner outer left right bands out time)
    (held : Stored route s ptr) :
    ∃setup,Linked route sta mov log rows frame inner outer ptr left right bands out time setup ∧
      time+setup≤time+overhead log := by
  obtain ⟨setup,complete,paid⟩ := (tree_iff.mp run).linked held
  exact ⟨setup,complete,Nat.add_le_add_left paid time⟩

theorem fresh_run {sl : Slice (SiteInput S)}
    {log : RecordedEvents W p q (.fresh sl) es} {rows : SliceRows p.point q.point sl}
    {frame : CandidateFrame table p.point q.point sl}
    (run : treeRun route sta mov log rows frame inner outer left right bands out time) :
    ∃ptr k setup,Assemble route (.fresh sl) ptr k ∧
      Linked route sta mov log rows frame inner outer ptr left right bands out time setup ∧
      time+k+setup≤time+prepare sl+overhead log := by
  obtain ⟨ptr,k,prep,stored,fee⟩ := assemble route sl
  obtain ⟨setup,done_,paid⟩ := linked_run run stored
  exact ⟨ptr,k,setup,prep,done_,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
