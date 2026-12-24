module

public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanExecution
public import DCH.Merger.Machine.StationOutside

/-! The two pointer results, together with the source anchors, are the only
range arguments to the acquisition step. The sites index the proof of the scan. -/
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

def guardRun (book : StationStore) (slots : Array ℕ) (k : Mem) (l r : Point)
    (sta : EdgeTape (UpperChain S) EdgeLabels) (mov : EdgeTape D EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray D)
    (bs : List (SiteBand S T G)) (src : PacketStream PhaseRef)
    (t v : Mem) (d : Bool) (res : CallResult (StreamState d)) : Prop :=
  let found := nearStations book d slots (k.reg 60) (k.reg 61) l r
  let outside := readOutside book d slots (k.reg 60) (k.reg 61) l r
  ∃ input outer out,found.ret=some input ∧ outside.ret=some outer ∧
    scanAt outer input.route sta mov base valid sites arr input.head input.seeds bs src t v d out ∧
    res=chargePass v.size (found.time+outside.time) out

theorem read_guards (book : StationStore) (slots : Array ℕ) (k : Mem) (d : Bool) (l r : Point)
    {port : Old → EndPort} {nameAt : Old → ℕ} (line : StationLine book nameAt port whole)
    (hp : k.reg 60=.ptr (nameAt c)) (hq : k.reg 61=.ptr (nameAt e))
    (reached : patch.old.Reached l r) (gap : patch.old.low.point.1<l.1 ∧ r.1<patch.old.high.point.1)
    (short : patch.old.localPart.live.records.length≤26) :
    let found := loadStations book d slots (k.reg 60) (k.reg 61) l r
    (∃ x,found.ret=some x ∧ x.head.Valid c ∧ List.Forall₂ StationSeed.Valid x.seeds part.live.records ∧
      x.route=⟨d,slots,patch.low.point.1,patch.high.point.1,port patch.old.low,port patch.old.high⟩) ∧
    found.time≤476 := by
  have len : part.live.records.length≤26 := by
    simp only [Expanded.localPart,Sites.append_records,List.length_append] at short
    omega
  rw [hp,hq,patch.lowColumn,patch.highColumn]
  obtain ⟨result,cost⟩ := load_stations line d slots patch.old reached gap len
  exact ⟨result,cost.le.trans (by omega)⟩

theorem guard_prefix {previous scale entry work m z n ticks : ℕ}
    (bounded : previous≤scale*prefixVolume entry work m z n)
    (spent : ticks≤476) :
    previous+ticks≤(scale+476)*prefixVolume entry work m z n := by
  rw [Nat.add_mul]
  exact Nat.add_le_add bounded (by unfold prefixVolume;omega)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
