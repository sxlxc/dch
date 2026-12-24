module

public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanTreeCall

/-! Costed endpoint processing for one reopened cell. Split the
outer range at a hit and pop the opposite end of the candidate slice.
The remainder receives the same crossing reference written into the
reverse packet. -/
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

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value

def entryRef (value : End → PhaseRef) : IE → Option PhaseRef
  | .fixed e => some (value e)
  | .inverted .. => none

def frontWork (z : Expenses) :=
  z.rounds+z.visits+z.rayWork+117*z.events+48*z.scans

/-- An aligned candidate interval takes four descriptor operations.
Each endpoint call also reserves twenty for the branch, two pointers,
one packet allocation and list concatenation. The search and trim
costs are read directly from the programs. -/
inductive OpenCall (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S) :
    (a b : Point) → Slice Input → AlignedArray D a.1 b.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → Prop
  | empty {a b : Point} {o : AlignedArray D a.1 b.1} (same : a.1=b.1) :
    OpenCall route sta mov base valid table a b sl o l r [] [] 2
  | tree {p q : End} (log : RecordedEvents W p q (.fresh sl) events)
      (rows : SliceRows p.point q.point sl) (frame : CandidateFrame table p.point q.point sl)
      (o : AlignedArray D p.point.1 q.point.1)
      (run : treeRun route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r bands packets ticks) :
    OpenCall route sta mov base valid table p.point q.point sl o (some l) (some r)
      ((bands.map StoredBand.band).map .ordinary) packets (ticks+4)
  | miss {a b : Point} (o : AlignedArray D a.1 b.1) (back : Bool)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (start : (if back then r else l)=none)
      (no : (boundaryScan sta mov (frame.aligned rows o.width base valid) o back).ret.1=none) :
    OpenCall route sta mov base valid table a b sl o l r [.reversed (.cut a.1) (.cut b.1)]
      [.reverse none none] ((boundaryScan sta mov (frame.aligned rows o.width base valid) o back).time+24)
  | prefixHit {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o false).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      (next : OpenCall route sta mov base valid table e.point b (trimSlice .low e.point.1 sl).1
        (o.split sorted _ pos).right (some ref_) r bs ps n) :
    OpenCall route sta mov base valid table a b sl o none r (.reversed (.cut a.1) (.equality e)::bs)
      (.reverse none (some ref_)::ps)
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o false).time+24+
        (o.split sorted _ pos).work+(trimSlice .low e.point.1 sl).2+n)
  | suffixHit {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o true).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      (next : OpenCall route sta mov base valid table a e.point (trimSlice .high e.point.1 sl).1
        (o.split sorted _ pos).left l (some ref_) bs ps n) :
    OpenCall route sta mov base valid table a b sl o l none (bs++[.reversed (.equality e) (.cut b.1)])
      (ps++[.reverse (some ref_) none])
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o true).time+24+
        (o.split sorted _ pos).work+(trimSlice .high e.point.1 sl).2+n)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
