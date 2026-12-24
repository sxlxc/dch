module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityPhasePorts

/-! Address-only closing pass for the working interval. Its input
contains the two phase output margins and the in-order band stream.
The only output exposed to the writer is four words per site. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Overlay
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

abbrev PortStream := PacketStream EndPort

def PortStream.collect (input : PortStream) : TimeM ℕ (Option (List GuardArgs)) := do
  let fused ← input.fuse
  readAll PortBand.args fused

variable (owner : SiteKey→ℕ) (pub faces : Point→EndRow)
local notation "enc" => portBand owner pub faces

def portStream (m : BandMargins S T G) (raw : List Bnd) : PortStream :=
  packetStream (endPort owner pub faces) m raw

theorem fuse_ports (m : BandMargins S T G) (raw : List Bnd) :
    (portStream owner pub faces m raw).fuse.ret=(m.close raw).map enc ∧
      (portStream owner pub faces m raw).fuse.time≤12*raw.length+37 :=
  fuse_packets (endPort owner pub faces) m raw

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}

theorem collect_ports (stream : PhaseStream patch arr work) :
    let input := portStream owner pub faces stream.margins stream.raw
    let rows := patch.window.live
    input.collect.ret=some ((drafts faces rows).map (Draft.args owner pub)) ∧
      input.collect.time≤12*n+12*rows.records.length+38 ∧
      input.collect.time≤12*work+12*rows.records.length+2054 := by
  obtain ⟨eq,bill⟩ := fuse_ports owner pub faces stream.margins stream.raw
  rw [←stream.closed] at eq
  obtain ⟨out,paid⟩ := request_ports owner pub faces patch.window.live
  have bound := stream.paid
  have size := stream.length
  simp only [PortStream.collect,TimeM.ret_bind,TimeM.time_bind,eq,out,paid]
  exact ⟨trivial,by omega,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
