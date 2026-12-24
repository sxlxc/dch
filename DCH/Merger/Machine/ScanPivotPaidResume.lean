module

public import DCH.Merger.Machine.ScanPivotPaidOpen
import Mathlib.Tactic

/-! Resume a suspended cell from its two saved endpoints. A retracted endpoint runs the same exact linked split and classifies its loaded row before both fresh openings. -/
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
variable {K : Finset Shortcut}

inductive ResumeRun (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S)
    {p q : PointCertificate S V K} (s : PayloadState S) (task : Task L s) :
    (a : Former p T (discretize T G) G) → (b : Former q T (discretize T G) G) →
    AlignedArray D a.endpoint.point.1 b.endpoint.point.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → ℕ → Prop
  | held (c d : PointCertificate S T G) (left : p.origin=c.origin) (right : q.origin=d.origin)
      (log : RecordedEvents W (.selected c) (.selected d) s events)
      (rows : SliceRows c.origin d.origin s.rows) (frame : CandidateFrame table c.origin d.origin s.rows)
      (o : AlignedArray D c.origin.1 d.origin.1)
      (run : Linked route sta mov log rows frame (frame.aligned rows o.width base valid)
        o ports load task l r resultList ps ticks escrow) :
    ResumeRun ports load route sta mov base valid table s task (.retains c left) (.retains d right) o (some l) (some r)
      ((resultList.map StoredBand.band).map .ordinary) ps (ticks+4) (resultList.flatMap StoredBand.slots) escrow
  | split {a : Former p T U G} {b : Former q T U G} (inv : a.red=none ∨ b.blue=none) (op : StoredOpening a b s) (u : IE)
      (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
      (pos : u.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1)
      {tag : Option PhaseRef} {lp : Open L (s.rows.left (op.i+1) op.bound)} {rp : Open L (s.rows.right (op.i+1) op.bound)}
      (cut : SplitAt ports load op.history (fun x => x.test a.red b.blue) task op.bound tag lp rp charge)
      (hit : u.point=(s.rows.get op.i op.bound).p)
      (pick : (if (o.split sorted _ pos).vertical.2<u.point.2 then some none else tag.map some)=some chosenRef)
      (left : OpenRun ports load route sta mov base valid table a.endpoint.point u.point (s.rows.left (op.i+1) op.bound) lp
        (o.split sorted _ pos).left l chosenRef resultList xs m first k)
      (right : OpenRun ports load route sta mov base valid table u.point b.endpoint.point (s.rows.right (op.i+1) op.bound) rp
        (o.split sorted _ pos).right chosenRef r H ys n last i) :
    ResumeRun ports load route sta mov base valid table s task a b o l r (resultList++H) (xs++ys)
      (charge+(o.split sorted _ pos).work+m+n+18) (first++last) (k+i)

variable {a b : Point}
  {o : AlignedArray (UpperChain (discretize T G)) a.1 b.1} {l r : Option PhaseRef}
  {bs : List (SiteBand S T G)} {ps : List SourcePacket} {time : ℕ} {kept : List SearchSlot}
  {arr : ColumnArray (UpperChain (discretize T G))}
  {ports : ProbeTree.Interval.Ports L} {work after : ℕ}

variable {u v : PointCertificate S V K} {src : Former u T (discretize T G) G}
  {dst : Former v T (discretize T G) G}
  {outer : AlignedArray (UpperChain (discretize T G)) src.endpoint.point.1 dst.endpoint.point.1}

theorem ResumeRun.book {task : Task L s}
    (run : ResumeRun ports load route sta mov base validBase table s task src dst outer l r bs ps work kept after) :
    Book table L kept after := by
  cases run with
  | held _ _ _ _ _ _ _ _ step => exact step.book
  | split _ _ _ _ _ _ _ _ left right => exact left.book.append right.book

theorem resume (run : Pivot.Resume route sta mov base validBase table s src dst outer l r bs ps time kept)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (idx : Indexed route L load s.rows) (task : Task L s) (h : History s) :
    ∃work after, ResumeRun ports load route sta mov base validBase table s task src dst outer l r bs ps work kept after ∧
      work+after≤deposit task+6000*time := by
  cases run with
  | held c d left right log rows frame o step =>
    obtain ⟨k,n,linked,paid⟩ := tree (tree_iff.mpr step) keys ports idx task h
    exact ⟨_,_,.held c d left right log rows frame o linked,by omega⟩
  | split inv op u o pos pick left right =>
    obtain ⟨hit,chosen⟩ := reopened_iff.mp pick
    obtain ⟨lp,rp,k,cut,paid⟩ := split_price keys ports idx task h op.history _ op.bits op.bound op.observed
    obtain ⟨_,_,front,fee⟩ := opening left keys ports (idx.sub (Nat.zero_le _) op.bound) lp
    obtain ⟨_,_,back,cost⟩ := opening right keys ports (idx.sub (by have := op.bound;omega) le_rfl) rp
    refine ⟨_,_,.split inv op u _ pos cut hit ?_ front back,?_⟩
    · rw [congrArg Prod.snd hit]
      exact chosen
    · unfold StoredOpening.work
      omega

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
