module

public import DCH.Merger.Machine.ScanEmission

/-! Run one ordinary refinement with the original candidate
offsets, indexed outer subdivisions and actual scan replies. The
computed splitter work includes all trims at inversion boundaries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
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

variable {route : Router} {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {bs : List (StoredBand S T G)} {work : ℕ} {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es}
  {rs : List (ScanReply EdgeLabels EdgeLabels)}
local notation "fits_" => Router.Fits route sta mov value
local notation "emit_" => fun b => packetBand value (SiteBand.ordinary (StoredBand.band b))

theorem routed_plan (log : RecordedEvents W p q s es) :
    Subdivision S T G p.point.1 q.point.1 es := by
  induction log with
  | stop => exact .stop ..
  | selected a c eq l r _ _ il ir =>
    exact .selected _ _ _ c eq (by rw [←eq];exact ⟨l.1,r.1⟩) il ir
  | inverted a e g hit _ _ il ir => exact .inverted _ _ _ e g hit.left hit.right il ir

def treeRun (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (log : RecordedEvents W p q s es) (rows : SliceRows p.point q.point s.rows)
    (frame : CandidateFrame table p.point q.point s.rows)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1)
    (outer : AlignedArray (UpperChain U) p.point.1 q.point.1)
    (left right : PhaseRef) (bands : List (StoredBand S T G)) (out : List SourcePacket)
    (time : ℕ) : Prop :=
  ∃ split views rank credit send,
    log.Output bands split ∧
    ArraySubdivision (upperChain_increasing U) outer es views rank credit ∧
    let direct := log.direct table rows frame inner
    let answers := inspectLog sta mov es (direct.emit []) views
    deliver route log left right answers.ret out send ∧
    time=split+direct.work+rank+answers.time+send

theorem tree_run (fit : fits_) (paid : log.Production bs work)
    (valid : EventList W p q es) (rows : SliceRows p.point q.point s.rows)
    (frame : CandidateFrame table p.point q.point s.rows)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1)
    (outer : AlignedArray (UpperChain U) p.point.1 q.point.1)
    (low : route.lo≤p.point.1) (high : q.point.1≤route.hi) :
    ∃time,treeRun route sta mov log rows frame inner outer (value p) (value q) bs (bs.map emit_) time ∧
      time≤work+outer.credit+(es.map (PhaseEvent.work W)).sum+117*es.length+9 := by
  let direct := log.direct table rows frame inner
  obtain ⟨views,rank,credit,split⟩ := (routed_plan log).locate (upperChain_increasing U) outer
  obtain ⟨checked,examined⟩ := inspectLog_exact sta mov direct.fits split.each valid.realized
  have sent := deliver_exact fit paid.output frame low high checked
  let reply := inspectLog sta mov es (direct.emit []) views
  refine ⟨work+direct.work+rank+reply.time+(48*es.length+8),
    ⟨work,views,rank,credit,_,paid.output,split,sent,rfl⟩,?_⟩
  have i := direct.cost
  have o := split.cost
  unfold reply
  omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
