module

public import DCH.Merger.Machine.ScanNarrow
public import DCH.Merger.Machine.LostEqualityResolvePackets
import Mathlib.Tactic

/-! Extract the crossing requests from the working stream. The right
margin contributes no request, and the left endpoint field is never
read. The scan does not fetch an exterior station or fuse the bands. -/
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


def SourceStream.direct (src : SourceStream) : TimeM ℕ (List Shells) := do
  TimeM.tick (6*src.pre.length+2)
  scanRequests (src.pre++src.bands)

theorem requests_list (bs : List SourcePacket) :
    (scanRequests bs).ret=bs.filterMap SourcePacket.request ∧
    (scanRequests bs).time=12*bs.length+1 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [scanRequests,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,
      TimeM.time_pure,ih.1,ih.2,List.length_cons,List.filterMap_cons]
    cases x.request <;> exact ⟨rfl,by omega⟩

theorem request_push (x : SourcePacket) (xs : List SourcePacket) :
    (BandPacket.push x xs).filterMap SourcePacket.request=(x::xs).filterMap SourcePacket.request := by
  unfold BandPacket.push
  split <;> rfl

theorem request_fold (xs ys : List SourcePacket) :
    (pushAll BandPacket.push ys xs).ret.filterMap SourcePacket.request=
      xs.filterMap SourcePacket.request++ys.filterMap SourcePacket.request := by
  rw [(push_all ..).1]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,request_push,List.filterMap_cons,List.filterMap_cons,ih]
    cases x.request <;> rfl

theorem requests_fused (src : SourceStream) :
    (scanRequests src.fuse.ret).ret=src.pre.filterMap SourcePacket.request++
      (src.bands.filterMap SourcePacket.request++src.post.filterMap SourcePacket.request) := by
  simp only [(requests_list _).1,PacketStream.fuse,TimeM.ret_bind,request_fold,
    List.filterMap_nil,List.append_nil]

theorem direct_skip (src : SourceStream) (r : Router)
    (closed : src.post.filterMap SourcePacket.request=[]) :
    (SourceStream.direct (r.reframe src)).ret=(scanRequests src.fuse.ret).ret := by
  have head_ : (r.reframe src).pre.filterMap SourcePacket.request=
      src.pre.filterMap SourcePacket.request := by
    simp only [Router.reframe,List.filterMap_map]
    rfl
  rw [requests_fused,closed,List.append_nil]
  simp only [SourceStream.direct,TimeM.ret_bind,(requests_list _).1,List.filterMap_append,head_]
  rfl

theorem post_closed (m : BandMargins S T G) (side : Margin p q) (right : m.Right side)
    (name : SiteEnd S T G → PhaseRef) (end_ : ∀z : EqEnd,z.point.1=q.point.1 →
      (name (.equality z)).request=none) :
    (m.back.map (packetBand name)).filterMap SourcePacket.request=[] := by
  cases side with
  | same =>
    change m.right=none at right
    simp [BandMargins.back,right]
  | inverted i j =>
    obtain ⟨z,k,at_,eq⟩ := right
    simp only [BandMargins.back,eq,List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil]
    have hit := end_ z (congrArg Prod.fst at_)
    have done : SourcePacket.request (packetBand name (.reversed k.reverseEnd (.equality z)))=none := hit
    rw [done]

open CertificateDifference (Proposal)
variable (owner : SiteKey → ℕ) (pub faces : Point → EndRow) (edges : Point → Proposal)
local notation "input_" => sourceRef owner pub faces edges
  (Prod.fst (SiteEnd.point (ArchivePatch.low patch))) (Prod.fst (SiteEnd.point (ArchivePatch.high patch)))

theorem direct_requests (phase : PhaseStream patch arr work) (r : Router) :
    let out := SourceStream.direct (r.reframe (packetStream input_ phase.margins phase.raw))
    out.ret=(interior patch.window.live).map (fun q => shells (edges q)) ∧ out.time≤12*n+21 := by
  have closed := post_closed phase.margins _ phase.rightSource input_ (by
    intro z eq
    have high : (SiteEnd.equality z).point.1=patch.high.point.1 := eq.trans patch.highColumn.symm
    rw [source_saved _ _ _ _ _ _ (by rw [high];simp)]
    rfl)
  have out := direct_skip (packetStream input_ phase.margins phase.raw) r closed
  rw [(fuse_packets ..).1,←phase.closed,source_requests _ _ _ _ _ phase.span] at out
  refine ⟨out,?_⟩
  have small : phase.margins.front.length≤1 := by
    unfold BandMargins.front
    split <;> simp
  simp only [SourceStream.direct,Router.reframe,packetStream,TimeM.time_bind,
    TimeM.time_tick,(requests_list _).2,List.length_append,List.length_map,phase.length]
  omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
