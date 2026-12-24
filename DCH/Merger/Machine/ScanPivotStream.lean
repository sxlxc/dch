module

public import DCH.Merger.Machine.ScanPivotTape
public import DCH.Merger.Machine.ScanSavedStream
import Mathlib.Tactic

/-! Retain candidate labels on both the global scan and the narrowed stream used by the replacement. The same edge tapes, saved station seeds and array credits suffice. -/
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


local notation "Old" => SiteEnd S V G
variable {p q : SiteEnd S V G} {seeds : List StationSeed} {start : StationSeed}

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}


variable {local_ : Router} {l h : ℝ} {pk : PacketStream PhaseRef}
local notation "nar" => Router.Narrows S T G

def Stream (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bands : List (SiteBand S T G)) (out : PacketStream PhaseRef) (time : ℕ) (kept : List SearchSlot) : Prop :=
  ∃l r core t,
    route.reuse sta mov arr start=some l ∧
    Traversal route sta mov base valid table sites arr l seeds r bands core t kept ∧
    out=⟨route.prefixAt start.origin.1 l,core,route.suffixAt q.point.1 r⟩ ∧
    time=(arr.align start.origin.1).2.2.2+t+64


theorem stream_iff {bs : List (SiteBand S T G)} {ticks : ℕ} {kept : List SearchSlot}
    {sites : Sites table p q} :
    readStreamTape route sta mov base validBase sites arr start seeds bs pk ticks kept ↔
    Stream route sta mov base validBase sites arr start seeds bs pk ticks kept := by
  constructor <;> rintro ⟨l,r,core,t,entry,pass,eq,cost⟩
  · exact ⟨l,r,core,t,entry,traversal_iff.mp pass,eq,cost⟩
  · exact ⟨l,r,core,t,entry,traversal_iff.mpr pass,eq,cost⟩

theorem read_stream (stream : PhaseStream patch arr work)
    (tapes : Tape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi) :
    ∃t, Stream route sta mov base valid part.live arr start seeds stream.raw
      (packetStream value stream.margins stream.raw) t patch.window.live.slots ∧
      t≤60*work+SplitArray.potential arr.keys.size+9956 := by
  obtain ⟨t,run,paid⟩ := read_stream_tape stream (tape_iff.mpr tapes) fit border lo hi valid head pop ok model
  exact ⟨t,stream_iff.mp run,paid⟩

theorem local_stream (stream : PhaseStream patch arr work)
    (tapes : Tape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi)
    (bound : nar route local_ c.point.1 e.point.1) :
    let src := packetStream value stream.margins stream.raw
    ∃t, Stream local_ sta mov base valid part.live arr start seeds stream.raw
      (local_.reframe src) t patch.window.live.slots ∧ route.attach (local_.reframe src)=src ∧
      t≤60*work+SplitArray.potential arr.keys.size+9956 := by
  obtain ⟨t,run,attached,paid⟩ :=
    local_scan_tape stream (tape_iff.mpr tapes) fit border lo hi valid head pop ok model bound
  exact ⟨t,stream_iff.mp run,attached,paid⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
