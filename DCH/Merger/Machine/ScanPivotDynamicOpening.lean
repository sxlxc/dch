module

public import DCH.Merger.Machine.ScanPivotDynamicDeliver
import Mathlib.Tactic

/-! The fresh opening after losing an endpoint pops a boundary prefix or suffix before recursively issuing any splitter calls. It uses the exact physical child returned by the previous search. -/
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

inductive Opened (heap : Storage) (loc : Point → ℕ) (tape : List ℕ) (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S) :
    (a b : Point) → Slice Input → AlignedArray D a.1 b.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Tower Ptr 0 → List Descriptor → ℕ → ℕ → Prop
  | empty {a b : Point} {o : AlignedArray D a.1 b.1} (same : a.1=b.1) :
    Opened heap loc tape route sta mov base valid table a b sl o l r [] [] 2 [] root [] 0 0
  | tree {p q : End} (log : RecordedEvents W p q (.fresh sl) events)
      (rows : SliceRows p.point q.point sl) (frame : CandidateFrame table p.point q.point sl)
      (o : AlignedArray D p.point.1 q.point.1)
      (run : Pivot.Tree route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r bands packets ticks)
      (account : log.Output bands total) (le : total≤ticks)
      (go : Visit heap loc _ log (segmentOf tape sl) (vacant root) (Dynamic.bank root) book k u) :
    Opened heap loc tape route sta mov base valid table p.point q.point sl o (some l) (some r)
      ((bands.map StoredBand.band).map .ordinary) packets (ticks+4) (bands.flatMap StoredBand.slots) root book k u
  | miss {a b : Point} (o : AlignedArray D a.1 b.1) (back : Bool)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (start : (if back then r else l)=none)
      (no : (boundaryScan sta mov (frame.aligned rows o.width base valid) o back).ret.1=none) :
    Opened heap loc tape route sta mov base valid table a b sl o l r [.reversed (.cut a.1) (.cut b.1)]
      [.reverse none none] ((boundaryScan sta mov (frame.aligned rows o.width base valid) o back).time+24) [] root [] 0 0
  | prefixHit {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o false).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      (trim : Trim heap .low e.point.1 root child cost)
      (next : Opened heap loc tape route sta mov base valid table e.point b (trimSlice .low e.point.1 sl).1
        (o.split sorted _ pos).right (some ref_) r bs ps n kept child book k u) :
    Opened heap loc tape route sta mov base valid table a b sl o none r (.reversed (.cut a.1) (.equality e)::bs)
      (.reverse none (some ref_)::ps)
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o false).time+24+
        (o.split sorted _ pos).work+(trimSlice .low e.point.1 sl).2+n) kept root book (cost+k) u
  | suffixHit {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o true).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      (trim : Trim heap .high e.point.1 root child cost)
      (next : Opened heap loc tape route sta mov base valid table a e.point (trimSlice .high e.point.1 sl).1
        (o.split sorted _ pos).left l (some ref_) bs ps n kept child book k u) :
    Opened heap loc tape route sta mov base valid table a b sl o l none (bs++[.reversed (.equality e) (.cut b.1)])
      (ps++[.reverse (some ref_) none])
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o true).time+24+
        (o.split sorted _ pos).work+(trimSlice .high e.point.1 sl).2+n) kept root book (cost+k) u

variable {a b : Point} {sl : Slice (SiteInput S)}
  {o : AlignedArray (UpperChain (discretize T G)) a.1 b.1} {l r : Option PhaseRef}
  {bs : List (SiteBand S T G)} {ps : List SourcePacket} {t : ℕ} {kept : List SearchSlot}
  {arr : ColumnArray (UpperChain (discretize T G))}
  {book : List Descriptor} {k u : ℕ}

theorem opened (mem : Memory heap loc table tape)
    (run : Pivot.Opening route sta mov base validBase table a b sl o l r bs ps t kept)
    (seq : items tree=(segmentOf tape sl).map Ptr.cell) :
    ∃book k u,Opened heap loc tape route sta mov base validBase table a b sl o l r bs ps t kept tree book k u ∧
      Queue heap tape table kept book u ∧ k+u≤Dynamic.bank tree+20068*t := by
  induction run generalizing tree with
  | empty same => exact ⟨_,_,_,.empty same,.nil,by omega⟩
  | tree log rows frame o step =>
    obtain ⟨m,_,_,_,_,events,_,_,eq⟩ := tree_iff.mpr step
    obtain ⟨_,_,_,go,saved,paid⟩ := deliver mem frame
      (.fresh (mem.slice frame.backing) seq) (fun _ => trivial) events
    exact ⟨_,_,_,.tree log rows frame o step events (by omega) go,saved,by omega⟩
  | miss o back rows frame start no => exact ⟨_,_,_,.miss o back rows frame start no,.nil,by omega⟩
  | prefixHit o rows frame e pos answer _ ih =>
    obtain ⟨_,_,trim,_,rest,fee⟩ := clipped .low e.point.1 (mem.slice frame.backing) seq
    obtain ⟨_,_,_,go,saved,paid⟩ := ih rest
    exact ⟨_,_,_,.prefixHit o rows frame e pos answer trim go,saved,by omega⟩
  | suffixHit o rows frame e pos answer _ ih =>
    obtain ⟨_,_,trim,_,rest,fee⟩ := clipped .high e.point.1 (mem.slice frame.backing) seq
    obtain ⟨_,_,_,go,saved,paid⟩ := ih rest
    exact ⟨_,_,_,.suffixHit o rows frame e pos answer trim go,saved,by omega⟩

theorem Opened.project
    (run : Opened heap loc tape route sta mov base validBase table a b sl o l r bs ps t kept tree book k u) :
    Pivot.Opening route sta mov base validBase table a b sl o l r bs ps t kept := by
  induction run with
  | empty same => exact .empty same
  | tree log rows frame o step => exact .tree log rows frame o step
  | miss o back rows frame start no => exact .miss o back rows frame start no
  | prefixHit o rows frame e pos answer _ _ ih => exact .prefixHit o rows frame e pos answer ih
  | suffixHit o rows frame e pos answer _ _ ih => exact .suffixHit o rows frame e pos answer ih

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
