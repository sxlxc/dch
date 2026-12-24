module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityPhaseBands

/-! The same charged stack pass closes source packets and address
packets. Fusing reversed bands is independent of the representation
chosen for either endpoint. -/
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

variable {α : Type}

inductive BandPacket (α : Type) where
  | forward (start stop_ : α)
  | reverse (lo hi : Option α)

def BandPacket.push (b : BandPacket α) (bs : List (BandPacket α)) : List (BandPacket α) :=
  match b,bs with
  | .reverse lo none,.reverse none hi::rest => .reverse lo hi :: rest
  | _,_ => b::bs

structure PacketStream (α : Type) where
  pre : List (BandPacket α)
  bands : List (BandPacket α)
  post : List (BandPacket α)

def PacketStream.fuse (input : PacketStream α) : TimeM ℕ (List (BandPacket α)) := do
  TimeM.tick 10
  let tail_ ← pushAll BandPacket.push [] input.post
  let core ← pushAll BandPacket.push tail_ input.bands
  pushAll BandPacket.push core input.pre

variable (encode : SiteEnd S T G → α)

def packetAt : ReverseEnd S T G → Option α
  | .cut _ => none
  | .equality e => some (encode (.equality e))

def packetBand : Bnd → BandPacket α
  | .ordinary (.normal l r) => .forward (encode l) (encode r)
  | .ordinary (.inverted e f) => .reverse (packetAt encode (.equality e)) (packetAt encode (.equality f))
  | .reversed l r => .reverse (packetAt encode l) (packetAt encode r)

local notation "enc" => packetBand encode

private theorem push_encode (b : Bnd) (bs : List Bnd) :
    BandPacket.push (enc b) (bs.map enc)=(SiteBand.put b.normalize bs).map enc := by
  cases b with
  | ordinary b => cases b <;> rfl
  | reversed l r =>
    cases r with
    | equality => rfl
    | cut x =>
      cases bs with
      | nil => rfl
      | cons a tail =>
        cases a with
        | ordinary y => cases y <;> rfl
        | reversed i j => cases i <;> rfl

theorem push_packets (bs tail_ : List Bnd) :
    (pushAll BandPacket.push (tail_.map enc) (bs.map enc)).ret=
      (prependBands tail_ bs).ret.map enc ∧
    (pushAll BandPacket.push (tail_.map enc) (bs.map enc)).time=(prependBands tail_ bs).time := by
  unfold prependBands
  rw [(push_all ..).1,(push_all ..).1,(push_all ..).2,(push_all ..).2,List.length_map]
  refine ⟨?_,rfl⟩
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih]
    exact push_encode _ _ _

def packetStream (m : BandMargins S T G) (raw : List Bnd) : PacketStream α :=
  ⟨m.front.map enc,raw.map enc,m.back.map enc⟩

theorem fuse_packets (m : BandMargins S T G) (raw : List Bnd) :
    (packetStream encode m raw).fuse.ret=(m.close raw).map enc ∧
      (packetStream encode m raw).fuse.time≤12*raw.length+37 := by
  have back := push_packets encode m.back []
  have body := push_packets encode raw (prependBands [] m.back).ret
  have front := push_packets encode m.front (prependBands (prependBands [] m.back).ret raw).ret
  simp only [List.map_nil] at back
  have same := close_result m raw
  simp only [PacketStream.fuse,packetStream,closeBands,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,
    back.1,back.2,body.1,body.2,front.1,front.2] at same ⊢
  exact ⟨congrArg (List.map enc) same.1,same.2⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
