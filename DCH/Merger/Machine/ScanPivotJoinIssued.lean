module

public import DCH.Merger.Machine.ScanPivotJoinOrder
import Mathlib.Tactic

/-! Each suspended dispatch is charged on the exact call that generated its splitter log. The second branch reads the pivot of the actual reopening before descending into the two fresh openings. -/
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


open EqualityIndex.Pivot
inductive Issued (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) (index : Mark)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S)
    {p q : PointCertificate S V G} (s : PayloadState S) :
    (a : Former p T (discretize T G) G) → (b : Former q T (discretize T G) G) →
    AlignedArray D a.endpoint.point.1 b.endpoint.point.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → ℕ → ℕ → Prop
  | held (c d : PointCertificate S T G) (left : p.origin=c.origin) (right : q.origin=d.origin)
      (log : RecordedEvents W (.selected c) (.selected d) s events)
      (rows : SliceRows c.origin d.origin s.rows) (frame : CandidateFrame table c.origin d.origin s.rows)
      (o : AlignedArray D c.origin.1 d.origin.1)
      (run : Pivot.Tree route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r resultList ps ticks)
      (account : log.Output resultList total) (le : total≤ticks)
      (check : Checked heap loc layout_ log resultList total index k saved_) :
    Issued heap loc layout_ index route sta mov base valid table s (.retains c left) (.retains d right) o (some l) (some r)
      ((resultList.map StoredBand.band).map .ordinary) ps (ticks+4) (resultList.flatMap StoredBand.slots) k saved_
  | split {a : Former p T U G} {b : Former q T U G} (inv : a.red=none ∨ b.blue=none) (op : StoredOpening a b s) (u : IE)
      (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
      (pos : u.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1)
      (pick : Pivot.Reopened route op u.point (o.split sorted _ pos).vertical.2 chosenRef)
      (left : Opening route sta mov base valid table a.endpoint.point u.point (s.rows.left (op.i+1) op.bound)
        (o.split sorted _ pos).left l chosenRef resultList xs m front_)
      (right : Opening route sta mov base valid table u.point b.endpoint.point (s.rows.right (op.i+1) op.bound)
        (o.split sorted _ pos).right chosenRef r H ys n back_)
      (check : Cut heap loc layout_ op index k) :
    Issued heap loc layout_ index route sta mov base valid table s a b o l r (resultList++H) (xs++ys)
      (op.work+(o.split sorted _ pos).work+m+n+18) (front_++back_) k 0


variable {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {i : Mark}
  {p q : PointCertificate S V G} {s : PayloadState S}
  {a : Former p T (discretize T G) G} {b : Former q T (discretize T G) G}
  {o : AlignedArray (UpperChain (discretize T G)) a.endpoint.point.1 b.endpoint.point.1}

theorem issue (run : Pivot.Resume route sta mov base validBase table s a b o l r bs ps time kept)
    (win : Window heap loc s.rows (segmentOf layout_ s.rows)) (ready : Pending s i before) :
    ∃k u,Issued heap loc layout_ i route sta mov base validBase table s a b o l r bs ps time kept k u ∧
      k+u≤before+80*time := by
  cases run with
  | held c d left right log rows frame o run =>
    obtain ⟨m,_,_,_,_,events,_,_,eq⟩ := tree_iff.mpr run
    obtain ⟨k,u,check,fee⟩ := checked win ready events
    exact ⟨_,_,.held c d left right log rows frame o run events (by omega) check,by omega⟩
  | split inv op u o pos pick left right =>
    obtain ⟨k,check,fee⟩ := cut win ready op
    exact ⟨_,0,.split inv op u o pos pick left right check,by omega⟩

theorem Issued.project (step : Issued heap loc layout_ i route sta mov base validBase table s a b o l r
    bs ps time kept work after) :
    Pivot.Resume route sta mov base validBase table s a b o l r bs ps time kept := by
  cases step with
  | held c d left right log rows frame o run => exact .held c d left right log rows frame o run
  | split inv op u o pos pick left right => exact .split inv op u o pos pick left right

end Schedule

end DCH.Merger.Physical.PaperReplace.Direct.Junction
