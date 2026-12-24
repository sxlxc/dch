module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityPackets
public import DCH.Merger.Machine.LostEqualityInterior
public import DCH.Merger.Machine.LostEqualityPhasePorts

/-! A phase endpoint is either a known guard port or four source
pointers from the two supporting edges. The pass extracts crossing
requests only from right endpoints. Repetition as a left endpoint
does not incur another request. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open CertificateDifference (Proposal)
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

inductive PhaseRef where
  | known (port : EndPort)
  | crossing (src : Shells)

def PhaseRef.saved : PhaseRef → Option EndPort
  | .known port => some port
  | .crossing _ => none

def PhaseRef.request : PhaseRef → Option Shells
  | .known _ => none
  | .crossing src => some src

abbrev SourcePacket := BandPacket PhaseRef

def SourcePacket.start : SourcePacket → Option PhaseRef
  | .forward l _ => some l
  | .reverse l _ => l

def SourcePacket.stop : SourcePacket → Option PhaseRef
  | .forward _ r => some r
  | .reverse _ r => r

def SourcePacket.request (p : SourcePacket) := p.stop.bind PhaseRef.request

/-- A link read, two tag tests, a saved frame, four pointer reads,
a list cell, a write and the branch and return steps. -/
def scanRequests : List SourcePacket → TimeM ℕ (List Shells)
  | [] => do
    TimeM.tick 1
    pure []
  | a::as => do
    TimeM.tick 12
    let rest ← scanRequests as
    pure (match a.request with | none => rest | some s => s::rest)

def scanHigh (current : Option PhaseRef) : List SourcePacket → TimeM ℕ (Option PhaseRef)
  | [] => do
    TimeM.tick 1
    pure current
  | a::as => do
    TimeM.tick 4
    scanHigh a.stop as

def sourceBounds : List SourcePacket → TimeM ℕ (Option (EndPort × EndPort))
  | [] => do
    TimeM.tick 1
    pure none
  | a::as => do
    TimeM.tick 9
    let high ← scanHigh a.stop as
    pure (do
      let low ← a.start.bind PhaseRef.saved
      let last ← high.bind PhaseRef.saved
      return (low,last))

variable (encode : SiteEnd S T G → PhaseRef)
local notation "pack" => packetBand encode

theorem scan_requests {a b : End} (ss : Sites table a b) :
    (scanRequests (ss.bands.map pack)).ret=ss.records.filterMap (fun z => (encode z).request) ∧
    (scanRequests (ss.bands.map pack)).time=12*ss.records.length+1 := by
  induction ss with
  | done => exact ⟨rfl,rfl⟩
  | @step x y z cell rest ih =>
    simp only [Sites.bands,List.map_cons,scanRequests,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,
      TimeM.time_tick,TimeM.time_pure,ih.1,ih.2,Sites.records,List.filterMap_cons,List.length_cons]
    have end_ : SourcePacket.request (pack cell.band)=(encode y).request := by cases cell <;> rfl
    rw [end_]
    cases (encode y).request <;> exact ⟨rfl,by omega⟩

theorem scan_high {a b : End} (ss : Sites table a b) :
    (scanHigh (some (encode a)) (ss.bands.map pack)).ret=some (encode b) ∧
    (scanHigh (some (encode a)) (ss.bands.map pack)).time=4*ss.records.length+1 := by
  induction ss with
  | done => exact ⟨rfl,rfl⟩
  | @step x y z cell rest ih =>
    have end_ : SourcePacket.stop (pack cell.band)=some (encode y) := by cases cell <;> rfl
    simp only [Sites.bands,List.map_cons,scanHigh,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,
      end_,ih.1,ih.2,Sites.records,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem source_bounds {a b : End} (ss : Sites table a b) (span : a.point.1<b.point.1)
    {low high} (first : encode a=.known low) (last : encode b=.known high) :
    (sourceBounds (ss.bands.map pack)).ret=some (low,high) ∧
    (sourceBounds (ss.bands.map pack)).time≤4*ss.records.length+10 := by
  cases ss with
  | done => exact (lt_irrefl _ span).elim
  | @step x y z cell rest =>
    have beg : SourcePacket.start (pack cell.band)=some (encode a) := by cases cell <;> rfl
    have end_ : SourcePacket.stop (pack cell.band)=some (encode y) := by cases cell <;> rfl
    obtain ⟨out,bill⟩ := scan_high encode rest
    simp only [Sites.bands,List.map_cons,sourceBounds,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,
      TimeM.time_tick,TimeM.time_pure,end_,out,bill,Sites.records,List.length_cons,beg,first,last]
    exact ⟨rfl,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
