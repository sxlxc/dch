module

public import DCH.Merger.Machine.StationOutside
import Mathlib.Tactic

/-! Recover the two margin branches from the locally executed
prefix and suffix tests. This allows a second consumer to reuse the
ports read by the publication pass. -/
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


variable {m : BandMargins S T G} {pk : SourceStream}

theorem front_empty (margin : Margin p q) (ok : m.Left margin) (empty : m.front=[]) :
    p=q := by
  cases margin with
  | same => rfl
  | inverted =>
    obtain ⟨_,_,_,eq⟩ := ok
    simp [BandMargins.front,eq] at empty

theorem back_empty (margin : Margin p q) (ok : m.Right margin) (empty : m.back=[]) :
    q=p := by
  cases margin with
  | same => rfl
  | inverted =>
    obtain ⟨_,_,_,eq⟩ := ok
    simp [BandMargins.back,eq] at empty

variable {bs : List (SiteBand S T G)} {clock : ℕ} {l r : Point}
theorem branches (phase : PhaseStream patch arr work) {actual : ColumnArray (UpperChain U)}
    (pass : readStream route sta mov base validBase part.live actual start seeds bs pk clock)
    (origin : start.origin=c.point)
    (left : route.lo=min c.point.1 l.1) (right : route.hi=max e.point.1 r.1)
    (src : pk=route.reframe (packetStream value phase.margins phase.raw)) :
    patch.old.Reached l r := by
  obtain ⟨i,j,core,t,_,_,rfl,_⟩ := pass
  constructor
  · by_cases at_ : l.1<c.point.1
    · exact .inr at_
    left
    apply front_empty _ phase.leftSource
    have eq := congrArg PacketStream.pre src
    simpa [Router.reframe,packetStream,Router.prefixAt,left,origin,min_eq_left (le_of_not_gt at_)] using eq.symm
  · by_cases at_ : e.point.1<r.1
    · exact .inr at_
    left
    apply back_empty _ phase.rightSource
    have eq := congrArg PacketStream.post src
    simpa [Router.reframe,packetStream,Router.suffixAt,right,max_eq_left (le_of_not_gt at_)] using eq.symm

def firstShape (r : Router) (xs : List SourcePacket) :=
  xs=[] ∨ ∃e,xs=[.reverse (some (.known r.left)) e]

def lastShape (r : Router) (xs : List SourcePacket) :=
  xs=[] ∨ ∃e,xs=[.reverse e (some (.known r.right))]

theorem shaped_front (border : route.Borders value)
    (margin : Margin p q) (ok : m.Left margin) (lo : route.lo=p.point.1) :
    firstShape route (m.front.map (packetBand value)) := by
  cases margin with
  | same =>
    change m.left=none at ok
    exact .inl (by simp [BandMargins.front,ok])
  | inverted =>
    obtain ⟨g,k,same,eq⟩ := ok
    have hit := border.left g ((congrArg Prod.fst same).trans lo.symm)
    right
    simp only [BandMargins.front,eq,List.map_cons,List.map_nil,packetBand]
    exact ⟨_,congrArg (fun v => [BandPacket.reverse (some v) _]) hit⟩

theorem shaped_back (border : route.Borders value)
    (margin : Margin p q) (ok : m.Right margin) (hi : route.hi=q.point.1) :
    lastShape route (m.back.map (packetBand value)) := by
  cases margin with
  | same =>
    change m.right=none at ok
    exact .inl (by simp [BandMargins.back,ok])
  | inverted =>
    obtain ⟨g,k,same,eq⟩ := ok
    have hit := border.right g ((congrArg Prod.fst same).trans hi.symm)
    right
    simp only [BandMargins.back,eq,List.map_cons,List.map_nil,packetBand]
    exact ⟨_,congrArg (fun v => [BandPacket.reverse _ (some v)]) hit⟩

theorem replay_margins (phase : PhaseStream patch arr work) (local_ : Router)
    (border : route.Borders value) (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1) :
    let src := packetStream value phase.margins phase.raw
    route.attach (local_.reframe src)=src := by
  have x := shaped_front border _ phase.leftSource (lo.trans patch.lowColumn)
  have y := shaped_back border _ phase.rightSource (hi.trans patch.highColumn)
  unfold packetStream
  rcases x with h|⟨u,h⟩ <;> rcases y with k|⟨v,k⟩ <;> rw [h,k] <;> rfl

end DCH.Merger.Physical.PaperReplace.EqualityIndex
