module

public import DCH.Merger.Machine.ScanPivotDynamicPass
import Mathlib.Tactic

/-! The two untouched intervals keep their descriptors. Only the sites reached by this call issue dynamic work, with the new live queue spliced between the original intervals. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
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


open EqualityIndex.Pivot Dynamic
variable {tape : List ℕ} {tree : Tower Ptr 0}

variable  {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {marks book : List Descriptor}


variable {p q a b : SiteEnd S V G} {whole : Sites table p q} {part : whole.Local a b}
  {x y : SiteEnd S T G} {fresh : Sites table x y} {n : ℕ} {out : PacketStream PhaseRef}
  {seeds : List StationSeed} {start : StationSeed}
open Pivot.Shared.Incremental (old_slots new_slots)

def Packet (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (patch : ArchivePatch part fresh n) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bands : List (SiteBand S T G)) (out : PacketStream PhaseRef) (time : ℕ)
    (marks book : List Descriptor) (k u : ℕ) : Prop :=
  ∃l r core t front middle_ back i j v z placed,
    route.reuse sta mov arr start=some l ∧
    Queue heap layout_ table patch.old.front.slots front i ∧ Queue heap layout_ table part.live.slots middle_ j ∧
    Queue heap layout_ table patch.old.back.slots back v ∧ marks=front++(middle_++back) ∧
    Pass heap loc layout_ route sta mov base valid table part.live arr l seeds r bands core t
      patch.window.live.slots middle_ placed k z ∧
    out=⟨route.prefixAt start.origin.1 l,core,route.suffixAt b.point.1 r⟩ ∧
    time=(arr.align start.origin.1).2.2.2+t+64 ∧ u=i+(z+v) ∧ book=front++(placed++back)

theorem packet (patch : ArchivePatch part fresh n)
    (run : Pivot.Stream route sta mov base validBase part.live arr start seeds bs out time
      patch.window.live.slots)
    (src : Memory heap loc table layout_) (ready : Queue heap layout_ table whole.slots marks before) :
    ∃book k u,Packet heap loc layout_ route sta mov base validBase patch arr start seeds bs out time marks book k u ∧
      Queue heap layout_ table fresh.slots book u ∧ k+u≤before+20068*time := by
  obtain ⟨l,r,core,t,start,pass_,rfl,rfl⟩ := run
  rw [old_slots patch] at ready
  obtain ⟨_,_,i,_,head,rest,rfl,rfl⟩ := Queue.separate ready
  obtain ⟨_,_,_,v,body,tail,rfl,rfl⟩ := Queue.separate rest
  obtain ⟨_,k,z,check,saved,cost⟩ := pass pass_ src body
  rw [new_slots patch]
  exact ⟨_,k,i+(z+v),⟨_,_,_,_,_,_,_,_,_,_,_,_,start,head,body,tail,rfl,check,rfl,rfl,rfl,rfl⟩,
    head.append (saved.append tail),by omega⟩

theorem Packet.project {patch : ArchivePatch part fresh n}
    (bill : Packet heap loc layout_ route sta mov base validBase patch arr start seeds bs out time
      marks book work after) :
    Pivot.Stream route sta mov base validBase part.live arr start seeds bs out time patch.window.live.slots := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,entry,_,_,_,_,step,output,clock,_⟩ := bill
  exact ⟨_,_,_,_,entry,step.project,output,clock⟩



end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
