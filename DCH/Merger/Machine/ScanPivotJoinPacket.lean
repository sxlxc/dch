module

public import DCH.Merger.Machine.ScanPivotJoinPass
import Mathlib.Tactic

/-! The phase-I stream splits off the already ordered inactive prefixes and suffixes. Only the matching central pass issues probes. The two exterior parts retain their credits unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Schedule
open EqualityIndex Publish
open Cslib.Algorithms.Lean
variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Old" => SiteEnd S V G
local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
  {heap : Storage} {loc : Point → ℕ} {layout_ : List ℕ}
  {arr : ColumnArray (UpperChain (discretize T G))}
  {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {i : Mark} {marks : List Mark}


variable {p q a b : SiteEnd S V G} {whole : Sites table p q} {part : whole.Local a b}
  {x y : SiteEnd S T G} {fresh : Sites table x y} {n : ℕ} {out : PacketStream PhaseRef}
  {seeds : List StationSeed} {start : StationSeed}
open Pivot.Shared.Incremental (old_slots)

def Packet (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (patch : ArchivePatch part fresh n) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bands : List (SiteBand S T G)) (out : PacketStream PhaseRef) (time : ℕ)
    (marks : List Mark) (k u : ℕ) : Prop :=
  ∃l r core t front middle_ back i j v z,
    route.reuse sta mov arr start=some l ∧
    Marked patch.old.front.slots front i ∧ Marked part.live.slots middle_ j ∧
    Marked patch.old.back.slots back v ∧ marks=front++(middle_++back) ∧
    Pass heap loc layout_ route sta mov base valid table part.live arr l seeds r bands core t
      patch.window.live.slots middle_ k z ∧
    out=⟨route.prefixAt start.origin.1 l,core,route.suffixAt b.point.1 r⟩ ∧
    time=(arr.align start.origin.1).2.2.2+t+64 ∧ u=i+(z+v)

theorem packet (patch : ArchivePatch part fresh n)
    (run : Pivot.Stream route sta mov base validBase part.live arr start seeds bs out time
      patch.window.live.slots)
    (src : Memory heap loc table layout_) (ready : Marked whole.slots marks before) :
    ∃k u,Packet heap loc layout_ route sta mov base validBase patch arr start seeds bs out time marks k u ∧
      k+u≤before+80*time := by
  obtain ⟨l,r,core,t,start,pass_,rfl,rfl⟩ := run
  rw [old_slots patch] at ready
  obtain ⟨_,_,i,_,head,rest,rfl,rfl⟩ := separate ready
  obtain ⟨_,_,_,v,body,tail,rfl,rfl⟩ := separate rest
  obtain ⟨k,z,check,cost⟩ := pass pass_ src body
  exact ⟨k,i+(z+v),⟨_,_,_,_,_,_,_,_,_,_,_,start,head,body,tail,rfl,check,rfl,rfl,rfl⟩,by omega⟩

theorem Packet.project {patch : ArchivePatch part fresh n}
    (bill : Packet heap loc layout_ route sta mov base validBase patch arr start seeds bs out time
      marks work after) :
    Pivot.Stream route sta mov base validBase part.live arr start seeds bs out time patch.window.live.slots := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,entry,_,_,_,_,step,output,clock,_⟩ := bill
  exact ⟨_,_,_,_,entry,step.project,output,clock⟩

end Schedule

end DCH.Merger.Physical.PaperReplace.Direct.Junction
