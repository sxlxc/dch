module

public import DCH.Merger.Machine.ScanPivotColumns
import Mathlib.Tactic

/-! Thread the same suspended positions through the active stations and retain both unchanged wings. The paid stream includes alignment, boundary and reopened calls, every splitter visit, and the original edge scans. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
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



namespace Shared
open OracleArray.ProbeTree.Interval
local notation "IAnswer" => OracleArray.ProbeTree.Interval.Answer
local notation "ask" => OracleArray.ProbeTree.Interval.query
variable {ι : Type} {t : FingerTree.Links ι ℕ} {L : FingerTree.Layout t}
  {sl : Slice (SiteInput S)} {p q : SiteEnd S T G} {s : PayloadState S}
  {load : ι → Candidate S} {f : PayloadQuery s p q}


namespace Incremental
open OracleArray.ProbeTree.Replay
open Exact
local notation "Old" => SiteEnd S V G
variable {p q : SiteEnd S V G} {seeds : List StationSeed} {start : StationSeed}

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}


variable {local_ : Router} {l h : ℝ} {pk : PacketStream PhaseRef}
local notation "nar" => Router.Narrows S T G


variable {ports : ProbeTree.Interval.Ports L} {time before after : ℕ}

def PacketRun (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (patch : ArchivePatch part after_ n) (arr : ColumnArray D) (start : StationSeed) (seeds : List StationSeed)
    (bands : List (SiteBand S T G)) (out : PacketStream PhaseRef) (time before after : ℕ) : Prop :=
  ∃i j k z l r core m,
    Book table L patch.old.front.slots i ∧ Book table L part.live.slots j ∧ Book table L patch.old.back.slots k ∧
    before=i+(j+k) ∧ after=i+(z+k) ∧ route.reuse sta mov arr start=some l ∧
    PassRun ports load route sta mov base valid table part.live arr l seeds r bands core m
      patch.window.live.slots j z ∧
    out=⟨route.prefixAt start.origin.1 l,core,route.suffixAt e.point.1 r⟩ ∧
    time=(arr.align start.origin.1).2.2.2+m+64

theorem margin_empty {p q : Old} (m : Margin p q) : (m.sites table).slots=[] := by
  cases m <;> rfl

theorem old_slots (patch : ArchivePatch part after_ n) :
    whole.slots=patch.old.front.slots++(part.live.slots++patch.old.back.slots) := by
  calc
    _ = (part.before.append (part.live.append part.after)).slots := congrArg Sites.slots part.same
    _ = _ := by
      rw [patch.old.prefix_eq,patch.old.suffix_eq]
      simp only [Sites.slots_append,margin_empty,List.append_nil,List.nil_append]

theorem new_slots (patch : ArchivePatch part after_ n) :
    after_.slots=patch.old.front.slots++(patch.window.live.slots++patch.old.back.slots) := by
  calc
    _ = (patch.window.before.append (patch.window.live.append patch.window.after)).slots :=
      congrArg Sites.slots patch.window.same
    _ = _ := by rw [Sites.slots_append,Sites.slots_append,patch.prefixSlots,patch.suffixSlots]

theorem PacketRun.book {bs : List (SiteBand S T G)}
    (z : PacketRun ports load route sta mov base validBase patch arr start seeds bs pk time before after) :
    Book table L after_.slots after := by
  obtain ⟨_,_,_,_,_,_,_,_,head_,_,tail,_,rfl,_,pass,_⟩ := z
  rw [new_slots patch]
  exact head_.append (pass.book.append tail)

theorem packet (patch : ArchivePatch part after_ n) {bs : List (SiteBand S T G)}
    (z : Stream route sta mov base validBase part.live arr start seeds bs pk time patch.window.live.slots)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (store : Resident table route L load) (cached : Book table L whole.slots before) :
    ∃k after, PacketRun ports load route sta mov base validBase patch arr start seeds bs pk k before after ∧
      k+after≤before+6000*time := by
  obtain ⟨l,r,core,m,reuse_,run,rfl,rfl⟩ := z
  rw [old_slots patch] at cached
  obtain ⟨_,_,head_,rest,rfl⟩ := cached.split
  obtain ⟨_,_,live,tail,rfl⟩ := rest.split
  obtain ⟨k,n,go,fee⟩ := traversal run keys ports store live
  exact ⟨_,_,⟨_,_,_,_,l,r,core,k,head_,live,tail,rfl,rfl,reuse_,go,rfl,rfl⟩,by omega⟩

theorem read_packet (stream : PhaseStream patch arr work)
    (tapes : Tape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (store : Resident table route L load)
    (cached : Book table L whole.slots before) :
    ∃k after, PacketRun ports load route sta mov base valid patch arr start seeds stream.raw
      (packetStream value stream.margins stream.raw) k before after ∧
      Book table L after_.slots after ∧ k+after≤before+372000*work+59736000 := by
  obtain ⟨_,z,paid⟩ := read_stream stream tapes fit border lo hi valid head pop ok model
  obtain ⟨_,_,go,fee⟩ := packet patch z keys ports store cached
  have := columns_paid stream
  exact ⟨_,_,go,go.book,by omega⟩

theorem local_packet (stream : PhaseStream patch arr work)
    (tapes : Tape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (fit : fits_) (border : route.Borders value)
    (lo : route.lo=patch.low.point.1) (hi : route.hi=patch.high.point.1)
    (valid : ∀x,base.Valid x)
    (head : start.Valid c) (pop : List.Forall₂ StationSeed.Valid seeds part.live.records)
    (ok : GuardedArray arr c.point.1 e.point.1) (model : RoofSite S T U G route.lo route.hi)
    (bound : nar route local_ c.point.1 e.point.1)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (store : Resident table local_ L load)
    (cached : Book table L whole.slots before) :
    let src := packetStream value stream.margins stream.raw
    ∃k after, PacketRun ports load local_ sta mov base valid patch arr start seeds stream.raw
      (local_.reframe src) k before after ∧ route.attach (local_.reframe src)=src ∧
      Book table L after_.slots after ∧ k+after≤before+372000*work+59736000 := by
  obtain ⟨_,z,back,paid⟩ := local_stream stream tapes fit border lo hi valid head pop ok model bound
  obtain ⟨_,_,go,fee⟩ := packet patch z keys ports store cached
  have := columns_paid stream
  exact ⟨_,_,go,back,go.book,by omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
