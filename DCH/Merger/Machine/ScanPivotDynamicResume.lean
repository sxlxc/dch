module

public import DCH.Merger.Machine.ScanPivotDynamicReopen
import Mathlib.Tactic

/-! A suspended forward pair either survives or yields a pivot from its old descriptor and the two newly opened arms. Every call and the retained roots are witnessed together. -/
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

inductive Resumed (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) (index : Descriptor)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S)
    {p q : PointCertificate S V G} (s : PayloadState S) :
    (a : Former p T (discretize T G) G) → (b : Former q T (discretize T G) G) →
    AlignedArray D a.endpoint.point.1 b.endpoint.point.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → List Descriptor → ℕ → ℕ → Prop
  | held (c d : PointCertificate S T G) (left : p.origin=c.origin) (right : q.origin=d.origin)
      (log : RecordedEvents W (.selected c) (.selected d) s events)
      (rows : SliceRows c.origin d.origin s.rows) (frame : CandidateFrame table c.origin d.origin s.rows)
      (o : AlignedArray D c.origin.1 d.origin.1)
      (run : Pivot.Tree route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r resultList ps ticks)
      (account : log.Output resultList total) (le : total≤ticks)
      (check : Visit heap loc _ log (segmentOf layout_ s.rows) index before book k saved_) :
    Resumed heap loc layout_ index route sta mov base valid table s (.retains c left) (.retains d right) o (some l) (some r)
      ((resultList.map StoredBand.band).map .ordinary) ps (ticks+4) (resultList.flatMap StoredBand.slots) book k saved_
  | split {a : Former p T U G} {b : Former q T U G} (inv : a.red=none ∨ b.blue=none) (op : StoredOpening a b s) (u : IE)
      (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
      (pos : u.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1)
      (pick : Pivot.Reopened route op u.point (o.split sorted _ pos).vertical.2 chosenRef)
      (call : Reopen heap (segmentOf layout_ s.rows) op index before out k)
      (read : ∃u,out.focus=.cell u ∧ FingerTree.Code.read heap u 2=some (.ptr (loc (s.rows.get op.i op.bound).p)))
      (left : Opened heap loc layout_ route sta mov base valid table a.endpoint.point u.point (s.rows.left (op.i+1) op.bound)
        (o.split sorted _ pos).left l chosenRef resultList xs m front_ out.left low x i)
      (right : Opened heap loc layout_ route sta mov base valid table u.point b.endpoint.point (s.rows.right (op.i+1) op.bound)
        (o.split sorted _ pos).right chosenRef r H ys n back_ out.right high y j) :
    Resumed heap loc layout_ index route sta mov base valid table s a b o l r (resultList++H) (xs++ys)
      (op.work+(o.split sorted _ pos).work+m+n+18) (front_++back_) (low++high) (k+x+y) (i+j)


variable {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {index : Descriptor} {book : List Descriptor}
  {p q : PointCertificate S V G} {s : PayloadState S}
  {a : Former p T (discretize T G) G} {b : Former q T (discretize T G) G}
  {o : AlignedArray (UpperChain (discretize T G)) a.endpoint.point.1 b.endpoint.point.1}


theorem resumed (run : Pivot.Resume route sta mov base validBase table s a b o l r bs ps time kept)
    (mem : Memory heap loc table tape) (win : Window heap loc s.rows (segmentOf tape s.rows))
    (ready : Ready heap (segmentOf tape s.rows) s index before) :
    ∃book k u,Resumed heap loc tape index route sta mov base validBase table s a b o l r bs ps time kept book k u ∧
      Queue heap tape table kept book u ∧ k+u≤before+20068*time := by
  cases run with
  | held c d left right log rows frame o run =>
    obtain ⟨m,_,_,_,_,events,_,_,eq⟩ := tree_iff.mpr run
    obtain ⟨_,_,_,check,saved,fee⟩ := deliver (log:=log) mem frame ready (by simp [signal]) events
    exact ⟨_,_,_,.held c d left right log rows frame o run events (by omega) check,saved,by omega⟩
  | split inv op u o pos pick left right =>
    obtain ⟨out,k,check,ok,fee⟩ := ready.reopen win op
    have read := Gaps.named win op.bound ok
    obtain ⟨a,_,b⟩ := ok
    rw [←List.map_take,←take_segment _ op.bound] at a
    rw [Nat.add_sub_cancel,←List.map_drop,←drop_segment _ op.bound] at b
    obtain ⟨_,_,_,low,lq,price⟩ := opened mem left a
    obtain ⟨_,_,_,high,rq,paid⟩ := opened mem right b
    rw [Pieces.bank] at fee
    exact ⟨_,_,_,.split inv op u o pos pick check read low high,lq.append rq,by omega⟩

theorem Resumed.project (step : Resumed heap loc layout_ index route sta mov base validBase table s a b o l r
    bs ps time kept book work after) :
    Pivot.Resume route sta mov base validBase table s a b o l r bs ps time kept := by
  cases step with
  | held c d left right log rows frame o run => exact .held c d left right log rows frame o run
  | split inv op u o pos pick _ _ left right => exact .split inv op u o pos pick left.project right.project

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
