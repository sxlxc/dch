module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityPackets
public import DCH.Merger.Machine.LostEqualityPushGuard

/-! The address representation of phase bands. The execution uses
only local tag tests and projections. The address functions and
geometric keys occur in the simulation proof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

structure EndPort where
  guard : ℕ
  tag : Word
  face : Word

structure GuardArgs where
  left : Word
  right : Word
  guard : ℕ
  tag : Word

abbrev PortBand := BandPacket EndPort
abbrev PortBand.push := BandPacket.push (α:=EndPort)

def PortBand.args : PortBand → Option GuardArgs
  | .forward _ r => some ⟨.nil,.nil,r.guard,r.tag⟩
  | .reverse (some l) (some r) => some ⟨l.face,r.face,r.guard,r.tag⟩
  | _ => none

variable (owner : SiteKey→ℕ) (pub faces : Point→EndRow)

def Draft.args (d : Draft) : GuardArgs :=
  ⟨d.left,d.right,owner d.key,crossingWord pub d.key⟩

def endPort (b : End) : EndPort :=
  ⟨owner (ownerKey b),crossingWord pub (ownerKey b),
    match b with
    | .selected _ => .nil
    | .equality e => .ptr (faces e.point).addr⟩

def portAt : ReverseEnd S T G → Option EndPort :=
  packetAt (endPort owner pub faces)

def portBand : Bnd → PortBand := packetBand (endPort owner pub faces)

local notation "enc" => portBand owner pub faces

theorem push_ports (bs tail_ : List Bnd) :
    (pushAll PortBand.push (tail_.map enc) (bs.map enc)).ret=
      (prependBands tail_ bs).ret.map enc ∧
    (pushAll PortBand.push (tail_.map enc) (bs.map enc)).time=(prependBands tail_ bs).time :=
  push_packets (endPort owner pub faces) bs tail_

theorem request_ports {a b : End} (ss : Sites table a b) :
    (readAll PortBand.args (ss.bands.map enc)).ret=
      some ((drafts faces ss).map (Draft.args owner pub)) ∧
    (readAll PortBand.args (ss.bands.map enc)).time=12*ss.records.length+1 := by
  induction ss with
  | done => exact ⟨rfl,rfl⟩
  | step c rest ih =>
    cases c <;> simp only [Sites.bands,Sites.records,List.map_cons,drafts,readAll,TimeM.ret_bind,
      TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,ih.1,ih.2] <;>
      exact ⟨rfl,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
