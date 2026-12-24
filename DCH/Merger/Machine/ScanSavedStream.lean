module

public import DCH.Merger.Machine.ScanSavedPass
public import DCH.Merger.Machine.ScanAttach
import Mathlib.Tactic

/-! The router used by the actual read can be chosen after the update
window. Both of its margins refer to the same splitter stream, and the
part of the archive to publish is fixed by the pause results. -/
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

local notation "Old" => SiteEnd S V G
variable {p q : SiteEnd S V G} {seeds : List StationSeed} {start : StationSeed}

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}


variable {local_ : Router} {l h : ℝ} {pk : PacketStream PhaseRef}
local notation "nar" => Router.Narrows S T G

def readStreamTape (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bands : List (SiteBand S T G)) (out : PacketStream PhaseRef) (time : ℕ) (kept : List SearchSlot) : Prop :=
  ∃l r core t,
    route.reuse sta mov arr start=some l ∧
    PassReadTape route sta mov base valid table sites arr l seeds r bands core t kept ∧
    out=⟨route.prefixAt start.origin.1 l,core,route.suffixAt q.point.1 r⟩ ∧
    time=(arr.align start.origin.1).2.2.2+t+64

theorem readStreamTape.erase {bs : List (SiteBand S T G)} {ticks : ℕ} {kept : List SearchSlot}
    {sites : Sites table p q}
    (run : readStreamTape route sta mov base validBase sites arr start seeds bs pk ticks kept) :
    readStream route sta mov base validBase sites arr start seeds bs pk ticks := by
  obtain ⟨l,r,core,t,entry,pass,eq,cost⟩ := run
  exact ⟨l,r,core,t,entry,pass.erase,eq,cost⟩

theorem read_stream_tape (stream : PhaseStream patch arr work)
    (tapes : PassTape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi) :
    ∃t, readStreamTape route sta mov base valid part.live arr start seeds stream.raw
      (packetStream value stream.margins stream.raw) t patch.window.live.slots ∧
      t≤60*work+SplitArray.potential arr.keys.size+9956 := by
  have first_ := lo.trans patch.lowColumn
  have last_ := hi.trans patch.highColumn
  have low := first_.trans_le (patch.old.left.sites table).order
  have high := (patch.old.right.sites table).order.trans_eq last_.symm
  have pos : c.point.1∈Set.Icc c.point.1 e.point.1 := ⟨le_rfl,part.live.order⟩
  have entry := reuse_exact fit model stream.initial head ⟨low,part.live.order.trans high⟩ (ok _ pos)
  obtain ⟨last_,time,pass,charge⟩ := tapes fit valid pop ok low high model
  have prefix_ := prefix_exact border model first_ (part.live.order.trans high) stream.leftSource stream.initial
  have suffix_ := suffix_exact border model (hi.trans patch.highColumn) (low.trans part.live.order) stream.rightSource last_
  refine ⟨_,⟨_,_,_,_,entry,pass,?_,rfl⟩,?_⟩
  · rw [head.1,prefix_,suffix_]; rfl
  have firstCost := splitArrayBound arr.keys c.point.1
  change (arr.keys.search c.point.1).2+_+_≤_ at firstCost
  have costs := stream.firstWork
  have count := live_cuts stream
  rw [head.1,ColumnArray.align_spec]
  dsimp only [passAllowance,spent] at charge
  dsimp only at costs ⊢
  omega

theorem local_scan_tape (stream : PhaseStream patch arr work)
    (tapes : PassTape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi)
    (bound : nar route local_ c.point.1 e.point.1) :
    let src := packetStream value stream.margins stream.raw
    ∃t, readStreamTape local_ sta mov base valid part.live arr start seeds stream.raw
      (local_.reframe src) t patch.window.live.slots ∧ route.attach (local_.reframe src)=src ∧
      t≤60*work+SplitArray.potential arr.keys.size+9956 := by
  obtain ⟨_,wide,_⟩ := read_stream_tape stream tapes fit border lo hi valid head pop ok model
  have first_ := lo.trans patch.lowColumn
  have last_ := hi.trans patch.highColumn
  have low := first_.trans_le (patch.old.left.sites table).order
  have high := (patch.old.right.sites table).order.trans_eq last_.symm
  have pos : c.point.1∈Set.Icc c.point.1 e.point.1 := ⟨le_rfl,part.live.order⟩
  have sub := model.restrict bound.low bound.high
  have test := bound.fits fit
  obtain ⟨ll,rr⟩ := bound.covers
  have entry := reuse_exact test sub stream.initial head ⟨ll,part.live.order.trans rr⟩ (ok _ pos)
  obtain ⟨last_,time,pass,charge⟩ := tapes test valid pop ok ll rr sub
  have prefix_ := prefix_exact border model first_ (part.live.order.trans high) stream.leftSource stream.initial
  have suffix_ := suffix_exact border model (hi.trans patch.highColumn) (low.trans part.live.order) stream.rightSource last_
  refine ⟨_,⟨_,_,_,_,entry,pass,?_,rfl⟩,restore_margins wide.erase _,?_⟩
  · rw [head.1,bound.prefix_eq,bound.suffix_eq,prefix_,suffix_]
    rfl
  have firstCost := splitArrayBound arr.keys c.point.1
  change (arr.keys.search c.point.1).2+_+_≤_ at firstCost
  have costs := stream.firstWork
  have count := live_cuts stream
  rw [head.1,ColumnArray.align_spec]
  dsimp only [passAllowance,spent] at charge
  dsimp only at costs ⊢
  omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
