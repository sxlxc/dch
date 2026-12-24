module

public import DCH.Merger.Machine.ScanNarrow
import Mathlib.Tactic

/-! One first-phase cost envelope. A run uses a single choice of
bounds and exposes the exact time of that run. Neither the other
choices nor the proof of equivalence require executing another scan. -/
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

structure WindowRead (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bands : List (SiteBand S T G)) (out : PacketStream PhaseRef) (bound : ℕ) : Prop where
  full : ∃ticks, readStream route sta mov base valid sites arr start seeds bands out ticks ∧ ticks≤bound
  narrowed : ∀r, nar route r p.point.1 q.point.1 →
    ∃ticks, readStream r sta mov base valid sites arr start seeds bands (r.reframe out) ticks ∧ ticks≤bound

theorem read_window (stream : PhaseStream patch arr work) (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi) :
    ∃t, WindowRead route sta mov base valid part.live arr start seeds stream.raw
      (packetStream value stream.margins stream.raw) t ∧
      t≤60*work+SplitArray.potential arr.keys.size+9956 := by
  refine ⟨_,⟨read_stream stream fit border lo hi valid head pop ok model,?_⟩,le_rfl⟩
  intro local_ small
  have first_ := lo.trans patch.lowColumn
  have last_ := hi.trans patch.highColumn
  have low := first_.trans_le (patch.old.left.sites table).order
  have high := (patch.old.right.sites table).order.trans_eq last_.symm
  have pos : c.point.1∈Set.Icc c.point.1 e.point.1 := ⟨le_rfl,part.live.order⟩
  have sub := model.restrict small.low small.high
  have test := small.fits fit
  obtain ⟨ll,rr⟩ := small.covers
  have entry := reuse_exact test sub stream.initial head ⟨ll,part.live.order.trans rr⟩ (ok _ pos)
  obtain ⟨last_,time,pass,charge⟩ := pass_read test valid stream.account pop ok ll rr sub
  have prefix_ := prefix_exact border model first_ (part.live.order.trans high) stream.leftSource stream.initial
  have suffix_ := suffix_exact border model (hi.trans patch.highColumn) (low.trans part.live.order) stream.rightSource last_
  refine ⟨_,⟨_,_,_,_,entry,pass,?_,rfl⟩,?_⟩
  · rw [head.1,small.prefix_eq,small.suffix_eq,prefix_,suffix_]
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
