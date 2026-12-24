module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityRequests
public import DCH.Merger.Machine.LostEqualityRunStream

/-! The driver between guard selection and writing the new site
list. Its interface contains two saved ports and source addresses,
with no lists of successor guard addresses or public event handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open CertificateDifference (Proposal)
open Overlay
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

structure Requests where
  low : EndPort
  high : EndPort
  list : List SourcePacket
  requests : List Shells

abbrev SourceStream := PacketStream PhaseRef

def SourceStream.gather (src : SourceStream) : TimeM ℕ (Option Requests) := do
  let bands ← src.fuse
  let bounds ← sourceBounds bands
  let es ← scanRequests bands
  TimeM.tick 5
  pure (bounds.map (fun p => ⟨p.1,p.2,bands,es⟩))

/-- Copy caller registers into the scratch bank, supply the three
prime arguments, run the four-link code, return two words and discard
the bank. We also charge a full bank copy for returning to the caller. -/
def probeCost := R+3+positions.cost+2+R+1

def Requests.Probe (request : Requests) (v : Mem) (cur stop : Word) :=
  ∃k,(positions.code 5).Runs (prime v request.low.guard request.high.guard) k positions.cost v.size ∧
    k.heap=v.heap ∧ k.reg 52=cur ∧ k.reg 55=stop

def SourceStream.Resolve (src : SourceStream) (side : Bool) (v u : Mem) (batch : Batch) (work : ℕ) :=
  ∃request cur stop replies cost,src.gather.ret=some request ∧ request.Probe v cur stop ∧
    CrossBatch side cur stop v request.requests u replies cost ∧
    (attach side request.low request.list replies).ret=some batch.jobs ∧
    batch.low=request.low.guard ∧ batch.high=request.high.guard ∧
    work=src.gather.time+probeCost+cost+(attach side request.low request.list replies).time+3

def packetCost (n z : ℕ) := 12*n+16*z+53+probeCost+batchCost z+(20*z+2)+3

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}

variable (owner : SiteKey→ℕ) (pub faces : Point→EndRow) (edges : Point→Proposal)

local notation "ref_" => sourceRef owner pub faces edges (Prod.fst patch.low.point) (Prod.fst patch.high.point)
local notation "known_" => endPort owner pub faces

theorem gather_packets (stream : PhaseStream patch arr work) :
    let src := packetStream ref_ stream.margins stream.raw
    let req : Requests := ⟨known_ patch.low,known_ patch.high,patch.window.live.bands.map (packetBand ref_),
      (interior patch.window.live).map (fun q => shells (edges q))⟩
    (SourceStream.gather src).ret=some req ∧
    (SourceStream.gather src).time≤12*n+16*patch.window.live.records.length+53 := by
  obtain ⟨closed,time⟩ := fuse_packets ref_ stream.margins stream.raw
  rw [←stream.closed] at closed
  have low : ref_ patch.low=.known (known_ patch.low) := source_saved _ _ _ _ _ _ (by simp)
  have high : ref_ patch.high=.known (known_ patch.high) := source_saved _ _ _ _ _ _ (by simp)
  obtain ⟨bounds,height⟩ := source_bounds ref_ patch.window.live stream.span low high
  have samples := source_requests owner pub faces edges patch.window.live stream.span
  have spent := (scan_requests ref_ patch.window.live).2
  have len := stream.length
  simp only [SourceStream.gather,TimeM.time_bind,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure,
    closed,bounds,samples,spent]
  exact ⟨rfl,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
