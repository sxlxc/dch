module

public import DCH.Merger.Machine.ScanPivotExactEvents
import Mathlib.Tactic

/-! A complete deterministic event-tree replay on the resident index. Its charge has no child-tree construction term. Time includes the actual splitter, scan, inspection, publication and trimming clocks. -/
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

variable {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {out : List SourcePacket} {time : ℕ}
  {rows : SliceRows p.point q.point s.rows}
  {frame : CandidateFrame table p.point q.point s.rows}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {bands : List (StoredBand S T G)}

def Linked (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels)
    (log : RecordedEvents W p q s es) (rows : SliceRows p.point q.point s.rows)
    (frame : CandidateFrame table p.point q.point s.rows)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1)
    (outer : AlignedArray D p.point.1 q.point.1) (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S) (task : Task L s)
    (left right : PhaseRef) (bands : List (StoredBand S T G)) (out : List SourcePacket)
    (work after : ℕ) : Prop :=
  ∃split views rank credit charged,
    log.Output bands split ∧
    ArraySubdivision (upperChain_increasing U) outer es views rank credit ∧
    let direct := log.direct table rows frame inner
    let answers := inspectLog sta mov es (direct.emit []) views
    Events route ports load log task left right answers.ret out bands charged (48*es.length+8) after ∧
    work=charged+direct.work+rank+answers.time+(48*es.length+8)

theorem tree (original : treeRun route sta mov log rows frame inner outer left right bands out time)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load s.rows) (task : Task L s)
    (hist : History s) :
    ∃work after,Linked route sta mov log rows frame inner outer ports load task left right
      bands out work after ∧ work+after≤credit task+151*time := by
  obtain ⟨split,views,rank,credit,plan,layout,sent,rfl⟩ := tree_iff.mp original
  obtain ⟨cost,after,ran,paid⟩ := perform keys ports idx task hist plan sent
  refine ⟨_,after,⟨split,views,rank,credit,cost,plan,layout,ran,rfl⟩,?_⟩
  omega


theorem opened
    {log : RecordedEvents W p q (.fresh sl) es} {rows : SliceRows p.point q.point sl}
    {frame : CandidateFrame table p.point q.point sl}
    (original : treeRun route sta mov log rows frame inner outer left right bands out time)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load sl) (ends : Open L sl) :
    ∃work after,Linked route sta mov log rows frame inner outer ports load ends.start left right
      bands out work after ∧ work+after≤banked sl.size+151*time := by
  obtain ⟨work,after,ran,fee⟩ := tree original keys ports idx ends.start (fresh _)
  exact ⟨work,after,ran,by rwa [startup] at fee⟩

end Exact
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
