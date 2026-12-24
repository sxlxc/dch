module

public import DCH.Merger.ReverseInterval

public import DCH.Merger.Machine.ReversePacketRun
public import DCH.Merger.Machine.ReverseCrossRegistry

/-! Recover the two extreme Phase II contacts from the emitted packets.
A closed end keeps its old point. A single cut reads the new equality
from its packet. A double cut signals a join. The traversal, both
endpoint tests, and all crossing reads are charged here. -/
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

variable {fetch : ReadCross} {low high : Point} {d : Bool} {f : EdgeEquality S T G}
local notation "U" => discretize T G

/-- Three cases of the visible end tag. -/
inductive Tip (α : Type) where
  | closed
  | openAt (payload : α)
  | join

def decodeTip {α : Type} (d : Bool) : Option (BandPacket α) → Tip α
  | some (.reverse none none) => .join
  | some (.reverse none (some r)) => if d then .closed else .openAt r
  | some (.reverse (some l) none) => if d then .openAt l else .closed
  | _ => .closed

def readTip (fetch : ReadCross) (guard : Point) : Tip PhaseRef → TimeM ℕ (Option Point)
  | .closed => pure (some guard)
  | .join => pure none
  | .openAt r => do
    let hit ← fetch r
    pure (hit.map CrossFinger.point)

def boundaryPackets (fetch : ReadCross) (low high : Point) (xs : List SourcePacket) :
    TimeM ℕ (Option Point × Option Point) := do
  let fused ← pushAll BandPacket.push [] xs
  TimeM.tick (4*fused.length+8)
  let a ← readTip fetch low (decodeTip false fused.head?)
  let b ← readTip fetch high (decodeTip true fused.getLast?)
  pure (a,b)

def bandTip (d : Bool) (guard : Point) : Option Bnd → Option Point
  | some (.reversed (.cut _) (.cut _)) => none
  | some (.reversed (.cut _) (.equality r)) => if d then some guard else some r.point
  | some (.reversed (.equality l) (.cut _)) => if d then some l.point else some guard
  | _ => some guard

def HaveContacts (fetch : ReadCross) (L : List Point) (encode : End → PhaseRef) : Prop :=
  ∀g : X, fetch.Supplies L (encode (.equality g)) g.point

private theorem tip_bound (ok : HaveContacts fetch D encode) (d : Bool) (guard : Point) (x : Option Bnd) :
    let actual := readTip fetch guard (decodeTip d (x.map enc))
    actual.ret=bandTip d guard x ∧ actual.time≤128 := by
  have got (e : X) :
      let actual := readTip fetch guard (.openAt (encode (.equality e)))
      actual.ret=some e.point ∧ actual.time≤128 := by
    obtain ⟨⟨finger,ran,cur,same,_,_⟩,paid⟩ := ok e
    simpa only [readTip,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,ran,
      Option.map_some,same,Nat.add_zero,true_and] using paid
  cases x with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some b =>
    cases b with
    | ordinary b => cases b <;> exact ⟨rfl,Nat.zero_le _⟩
    | reversed a b =>
      cases a <;> cases b <;> cases d <;> first | exact ⟨rfl,Nat.zero_le _⟩ | exact got _

theorem boundary_packets (ok : HaveContacts fetch D encode) (low high : Point) (raw : List Bnd) :
    let read := boundaryPackets fetch low high (raw.map enc)
    let fused := SiteBand.fuse raw
    read.ret=(bandTip false low fused.head?,bandTip true high fused.getLast?) ∧
    read.time≤16*raw.length+265 := by
  have same : (pushAll BandPacket.push [] (raw.map enc)).ret=(SiteBand.fuse raw).map enc := by
    simpa only [List.map_nil,prependBands,(push_all ..).1,SiteBand.fuse] using (push_packets encode raw []).1
  have l := tip_bound ok false low (SiteBand.fuse raw).head?
  have r := tip_bound ok true high (SiteBand.fuse raw).getLast?
  have short := SiteBand.fuse_length raw
  simp only [boundaryPackets,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,
    TimeM.time_tick,same,(push_all ..).2,List.length_map,List.head?_map,List.getLast?_map]
  exact ⟨congrArg₂ Prod.mk l.1 r.1,by omega⟩

private theorem keep_left (guard : Point) (b : Bnd) (ok : b.leftCut=false) :
    bandTip false guard (some b)=some guard := by
  cases b with
  | ordinary => rfl
  | reversed a b => cases a with | cut => cases ok | equality => cases b <;> rfl

private theorem keep_right (guard : Point) (b : Bnd) (ok : b.rightCut=false) :
    bandTip true guard (some b)=some guard := by
  cases b with
  | ordinary => rfl
  | reversed a b => cases b with | cut => cases ok | equality => cases a <;> rfl

theorem boundary_left (clean : SiteBand.Fused U low.1 high.1 bands)
    (model : RoofSite S T U G low.1 high.1) (width : low.1≤high.1)
    (hit : AtBoundary false low bands f) :
    bandTip false low bands.head?=some f.point := by
  rcases hit with same|placed
  · have pos : f.point.1∈Set.Icc low.1 high.1 := by rw [same];exact ⟨le_rfl,width⟩
    have height : roof (UpperChain S) low.1≤roof (UpperChain U) low.1 :=
      same ▸ (f.height.symm.trans (model.frontier_height f.facing pos)).le
    rw [same]
    cases eq : bands.head? with
    | none => rfl
    | some b => exact keep_left low b (clean.no_left_cut height b (List.mem_of_mem_head? (by rw [eq];rfl)))
  · change SiteBand.reversed (.cut low.1) (.equality f)∈bands at placed
    obtain ⟨tail,rfl⟩ := clean.tiling.first_of_column placed rfl
    rfl

theorem boundary_right (clean : SiteBand.Fused U low.1 high.1 bands)
    (model : RoofSite S T U G low.1 high.1) (width : low.1≤high.1)
    (hit : AtBoundary true high bands f) :
    bandTip true high bands.getLast?=some f.point := by
  rcases hit with same|placed
  · have pos : f.point.1∈Set.Icc low.1 high.1 := by rw [same];exact ⟨width,le_rfl⟩
    have height : roof (UpperChain S) high.1≤roof (UpperChain U) high.1 :=
      same ▸ (f.height.symm.trans (model.frontier_height f.facing pos)).le
    rw [same]
    cases eq : bands.getLast? with
    | none => rfl
    | some b => exact keep_right high b (clean.no_right_cut height b (List.mem_of_getLast? eq))
  · change SiteBand.reversed (.equality f) (.cut high.1)∈bands at placed
    obtain ⟨front,rfl⟩ := clean.tiling.last_of_column placed rfl
    simp only [List.getLast?_concat];rfl

open CertificateDifference RepairBatch

def ReverseFingers.guard (aux : ReverseFingers) (faces : Point→EndRow) : GuardAccess :=
  fun p => (aux.saved (faces p).addr).map fun z => (z.before,z.after)

theorem ReverseFingers.Valid.guards {aux : ReverseFingers} {faces : Point→EndRow}
    {xs : List Physical.Cell} (valid : aux.Valid xs faces S V G K) :
    (aux.guard faces).Valid S V G K := by
  intro g
  obtain ⟨z,load,cur,_,a,b⟩ := valid.old g
  exact ⟨cur,by simp [ReverseFingers.guard,load,a,b]⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
