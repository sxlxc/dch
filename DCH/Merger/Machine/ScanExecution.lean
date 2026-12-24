module

public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanStreamCall
public import DCH.Merger.Machine.ReplacePacketReturn

/-! Sequential composition of the old-cell pass and publication.
The bands index the trace. The packet stream is the
output of the read and the input to publication. -/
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

/-- In the worst case every step allocates a word retained until
publication finishes. Keep at least the original heap in the peak. -/
def chargePass {σ : Type} (prior work : ℕ) (out : CallResult σ) : CallResult σ :=
  ⟨out.state,out.output,work+out.time,work+max prior out.peak⟩

def scanRun (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (sites : Sites table p q) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bs : List (SiteBand S T G)) (src : PacketStream PhaseRef)
    (t v : Mem) (d : Bool) (res : CallResult (StreamState d)) : Prop :=
  ∃ticks result,
    readStream route sta mov base valid sites arr start seeds bs src ticks ∧
    packetRun src t v d result ∧ res=chargePass v.size ticks result

theorem scan_prefix {previous scale entry work m z n size ticks : ℕ}
    (bounded : previous≤scale*prefixVolume entry work m z n)
    (init : SplitArray.potential size≤entry)
    (spent : ticks≤60*work+SplitArray.potential size+9956) :
    previous+ticks≤(scale+9956)*prefixVolume entry work m z n := by
  rw [Nat.add_mul]
  have pos : ticks≤9956*prefixVolume entry work m z n := by unfold prefixVolume;omega
  exact Nat.add_le_add bounded pos

end DCH.Merger.Physical.PaperReplace.EqualityIndex
