module

public import DCH.Merger.ReverseInterval

public import DCH.Merger.Machine.LostEqualitySourcePackets

/-! The linear scan for Phase II operates on the raw output of Phase I.
Fuse adjacent cut endpoints first. Only streaks with two equalities
enter ordinary refinement. The original fringe packets remain available. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Reestablish Overlay OracleArray TreeSplitter
open scoped Classical

variable {S T V : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd S T G
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K
local notation "rows_" => HeldSegment S K tab
variable {encode : SiteEnd S T G → PhaseRef} {raw bands : List (SiteBand S T G)}
local notation "enc" => packetBand encode

def BandPacket.retain {α : Type} : BandPacket α → Bool
  | .forward _ _ | .reverse (some _) (some _) => true
  | _ => false

def keepClosed {α : Type} (b : BandPacket α) (tail : List (BandPacket α)) :=
  if b.retain then b::tail else tail

def corePackets {α : Type} (xs : List (BandPacket α)) : TimeM ℕ (List (BandPacket α)) := do
  let fused ← pushAll BandPacket.push [] xs
  pushAll keepClosed [] fused

def closedBands (raw : List Bnd) := (SiteBand.fuse raw).filter (fun b => !b.fringe)

theorem keep_closed (encode : End → PhaseRef) (xs : List Bnd) :
    (xs.map (packetBand encode)).foldr keepClosed []=(xs.filter fun b => !b.fringe).map (packetBand encode) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons,List.foldr_cons,ih,List.filter_cons]
    cases b with
    | ordinary b => cases b <;> rfl
    | reversed x y => cases x <;> cases y <;> rfl

theorem core_packets (encode : End → PhaseRef) (raw : List Bnd) :
    (corePackets (raw.map (packetBand encode))).ret=(closedBands raw).map (packetBand encode) ∧
    (corePackets (raw.map (packetBand encode))).time≤24*raw.length+2 ∧
    (closedBands raw).length≤raw.length := by
  have same := (push_packets encode raw []).1
  simp only [List.map_nil,prependBands,(push_all _ raw []).1] at same
  change _=(SiteBand.fuse raw).map (packetBand encode) at same
  simp only [corePackets,TimeM.ret_bind,TimeM.time_bind,same,(push_all ..).1,(push_all ..).2,
    List.length_map,keep_closed,closedBands]
  have short := SiteBand.fuse_length raw
  exact ⟨trivial,by omega,(List.length_filter_le ..).trans short⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
