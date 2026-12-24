module

public import DCH.Merger.Machine.StationNear
public import DCH.Merger.Machine.ScanExecution
import Mathlib.Tactic

/-! The scan carries the guard ends of its two optional margins.
Publication can replace those two references in constant time, without
reading the core again. -/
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

/-- Restore at most two endpoint fields. Each nonempty margin is a
singleton and the middle list is retained by its head pointer. -/
def Router.attach (r : Router) (src : PacketStream PhaseRef) : PacketStream PhaseRef :=
  let pre := match src.pre with
    | [] => []
    | x::xs => .reverse (some (.known r.left)) (SourcePacket.stop x)::xs
  let post := match src.post with
    | [] => []
    | x::xs => .reverse (SourcePacket.start x) (some (.known r.right))::xs
  ⟨pre,src.bands,post⟩

theorem restore_margins {bs : List (SiteBand S T G)} {ticks : ℕ}
    (full : readStream route sta mov base validBase part.live arr start seeds bs pk ticks)
    (r : Router) : route.attach (r.reframe pk)=pk := by
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := full
  simp only [Router.prefixAt,Router.suffixAt]
  split <;> split <;> rfl

theorem local_scan (stream : PhaseStream patch arr work) (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi)
    (bound : nar route local_ c.point.1 e.point.1) :
    let src := packetStream value stream.margins stream.raw
    ∃t, readStream local_ sta mov base valid part.live arr start seeds stream.raw
      (local_.reframe src) t ∧ route.attach (local_.reframe src)=src ∧
      t≤60*work+SplitArray.potential arr.keys.size+9956 := by
  obtain ⟨_,result,cap⟩ := read_window stream fit border lo hi valid head pop ok model
  obtain ⟨_,exec,paid⟩ := result.narrowed local_ bound
  obtain ⟨_,wide,_⟩ := result.full
  exact ⟨_,exec,restore_margins wide _,paid.trans cap⟩

def scanAt (outer local_ : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bs : List (SiteBand S T G)) (src : PacketStream PhaseRef)
    (t v : Mem) (d : Bool) (res : CallResult (StreamState d)) : Prop :=
  ∃ticks result,
    readStream local_ sta mov base valid sites arr start seeds bs (local_.reframe src) ticks ∧
    outer.attach (local_.reframe src)=src ∧
    packetRun src t v d result ∧ res=chargePass v.size ticks result

end DCH.Merger.Physical.PaperReplace.EqualityIndex
