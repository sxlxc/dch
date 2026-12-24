module

public import DCH.Merger.Machine.ScanPivotBooked
import Mathlib.Tactic

/-! Fresh openings handle both kinds of boundary scan and carry the trimmed fingers to the recursive call. Their linked clocks include each pop and all saved output credit. -/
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
inductive OpenRun (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S) :
    (a b : Point) → (sl : Slice Input) → Open L sl → AlignedArray D a.1 b.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → ℕ → Prop
  | empty {sl : Slice Input} {tips : Open L sl} {a b : Point} {o : AlignedArray D a.1 b.1} (same : a.1=b.1) :
    OpenRun ports load route sta mov base valid table a b sl tips o l r [] [] 2 [] 0
  | tree {sl : Slice Input} {p q : End} {tips : Open L sl} (log : RecordedEvents W p q (.fresh sl) events)
      (rows : SliceRows p.point q.point sl) (frame : CandidateFrame table p.point q.point sl)
      (o : AlignedArray D p.point.1 q.point.1)
      (run : Linked route sta mov log rows frame (frame.aligned rows o.width base valid)
        o ports load tips.start l r bands packets ticks escrow) :
    OpenRun ports load route sta mov base valid table p.point q.point sl tips o (some l) (some r)
      ((bands.map StoredBand.band).map .ordinary) packets (ticks+4) (bands.flatMap StoredBand.slots) escrow
  | miss {sl : Slice Input} {tips : Open L sl} {a b : Point} (o : AlignedArray D a.1 b.1) (back : Bool)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (start : (if back then r else l)=none)
      (no : (boundaryScan sta mov (frame.aligned rows o.width base valid) o back).ret.1=none) :
    OpenRun ports load route sta mov base valid table a b sl tips o l r [.reversed (.cut a.1) (.cut b.1)]
      [.reverse none none] ((boundaryScan sta mov (frame.aligned rows o.width base valid) o back).time+24) [] 0
  | prefixHit {sl : Slice Input} {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o false).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      {tips : Open L sl} {child : Open L (trimSlice .low e.point.1 sl).1}
      (chop : Clip t load .low e.point.1 tips.tips child.tips (trimSlice .low e.point.1 sl).2)
      (next : OpenRun ports load route sta mov base valid table e.point b (trimSlice .low e.point.1 sl).1 child
        (o.split sorted _ pos).right (some ref_) r bs ps n kept escrow) :
    OpenRun ports load route sta mov base valid table a b sl tips o none r (.reversed (.cut a.1) (.equality e)::bs)
      (.reverse none (some ref_)::ps)
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o false).time+24+
        (o.split sorted _ pos).work+(trimSlice .low e.point.1 sl).2+n) kept escrow
  | suffixHit {sl : Slice Input} {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o true).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      {tips : Open L sl} {child : Open L (trimSlice .high e.point.1 sl).1}
      (chop : Clip t load .high e.point.1 tips.tips child.tips (trimSlice .high e.point.1 sl).2)
      (next : OpenRun ports load route sta mov base valid table a e.point (trimSlice .high e.point.1 sl).1 child
        (o.split sorted _ pos).left l (some ref_) bs ps n kept escrow) :
    OpenRun ports load route sta mov base valid table a b sl tips o l none (bs++[.reversed (.equality e) (.cut b.1)])
      (ps++[.reverse (some ref_) none])
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o true).time+24+
        (o.split sorted _ pos).work+(trimSlice .high e.point.1 sl).2+n) kept escrow

variable {a b : Point}
  {o : AlignedArray (UpperChain (discretize T G)) a.1 b.1} {l r : Option PhaseRef}
  {bs : List (SiteBand S T G)} {ps : List SourcePacket} {time : ℕ} {kept : List SearchSlot}
  {arr : ColumnArray (UpperChain (discretize T G))}
  {ports : ProbeTree.Interval.Ports L} {work after : ℕ}

theorem OpenRun.book {tips : Open L sl}
    (run : OpenRun ports load route sta mov base validBase table a b sl tips o l r bs ps work kept after) :
    Book table L kept after := by
  induction run with
  | empty => exact .nil
  | tree _ _ _ _ step => exact step.book
  | miss => exact .nil
  | prefixHit _ _ _ _ _ _ _ _ ih => exact ih
  | suffixHit _ _ _ _ _ _ _ _ ih => exact ih

theorem opening (run : Opening route sta mov base validBase table a b sl o l r bs ps time kept)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (idx : Indexed route L load sl) (tips : Open L sl) :
    ∃work after, OpenRun ports load route sta mov base validBase table a b sl tips o l r bs ps work kept after ∧
      work+after≤6000*time := by
  induction run with
  | empty same => exact ⟨_,_,.empty same,by omega⟩
  | tree log rows frame o step =>
    obtain ⟨k,n,linked,paid⟩ := opened (tree_iff.mpr step) keys ports idx tips
    exact ⟨_,_,.tree log rows frame o linked,by omega⟩
  | miss o back rows frame start no => exact ⟨_,_,.miss o back rows frame start no,by omega⟩
  | prefixHit o rows frame e pos answer _ ih =>
    obtain ⟨child,pop,hold,_⟩ := trim keys .low e.point.1 tips idx
    obtain ⟨k,n,next,paid⟩ := ih hold child
    exact ⟨_,_,.prefixHit o rows frame e pos answer pop next,by omega⟩
  | suffixHit o rows frame e pos answer _ ih =>
    obtain ⟨child,pop,hold,_⟩ := trim keys .high e.point.1 tips idx
    obtain ⟨k,n,next,paid⟩ := ih hold child
    exact ⟨_,_,.suffixHit o rows frame e pos answer pop next,by omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
