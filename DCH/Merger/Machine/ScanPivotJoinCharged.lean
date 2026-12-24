module

public import DCH.Merger.Machine.ScanPivotJoinIssued
import Mathlib.Tactic

/-! A charged forward cell has no joined traversal in the open case. The two-selected case runs the exact suspended call just extracted from the direct pass. -/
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
inductive Charged (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (tab : CandidateTable S)
    (arr : ColumnArray D) :
    {p q : Old} → StoredCell p q → Updated T U G p → Updated T U G q →
    Option PhaseRef → Option PhaseRef → List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Mark → ℕ → ℕ → Prop
  | opened (p q : Old) (s : Slice Input) (rows edge ord) (a : Updated T U G p) (b : Updated T U G q)
      (span : a.current.point.1≤b.current.point.1)
      (range : GuardedArray arr a.current.point.1 b.current.point.1)
      (run : Opening route sta mov base valid tab a.current.point b.current.point s
        (.init arr sorted _ _ span range) l r bs ps time kept) :
    Charged heap loc layout_ route sta mov base valid tab arr (.opened p q s rows edge ord) a b l r bs ps
      (alignmentWork arr a.current.point.1 b.current.point.1+time) kept none 0 0
  | suspended (p q : PointCertificate S V G) (s : PayloadState S) (rows gap colors)
      (a : Former p T U G) (b : Former q T U G)
      (span : a.endpoint.point.1≤b.endpoint.point.1)
      (range : GuardedArray arr a.endpoint.point.1 b.endpoint.point.1)
      (run : Issued heap loc layout_ index route sta mov base valid tab s a b (.init arr sorted _ _ span range)
        l r bs ps time kept k u) :
    Charged heap loc layout_ route sta mov base valid tab arr (.suspended p q s rows gap colors) (.selected p a) (.selected q b)
      l r bs ps (alignmentWork arr a.endpoint.point.1 b.endpoint.point.1+time) kept index k u


variable {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {i : Mark} {marks : List Mark}

variable {p q : SiteEnd S V G} {c : StoredCell p q}
  {a : Updated T (discretize T G) G p} {b : Updated T (discretize T G) G q}

def Assigned {p q : Old} : StoredCell p q → Mark → ℕ → Prop
  | .opened ..,i,n => i=none ∧ n=0
  | .suspended _ _ s ..,i,n => Pending s i n

theorem assigned (arc : Archived table p q)
    (h : Fit (p.point,q.point,numericToken arc.saved,signal p,signal q) i before) :
    Assigned arc.cell i before := by
  cases p <;> cases q
  all_goals try exact pending h
  all_goals cases h with
  | idle => exact ⟨rfl,rfl⟩
  | due edge _ => simp [signal] at edge

theorem forward (run : Pivot.Forward route sta mov base validBase table arr c a b l r bs ps time kept)
    (src : Memory heap loc table layout_) (frame : c.Framed table) (h : Assigned c i before) :
    ∃k u,Charged heap loc layout_ route sta mov base validBase table arr c a b l r bs ps time kept i k u ∧
      k+u≤before+80*time := by
  cases run with
  | opened p q sl rows edge ord a b span range run =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,0,.opened _ _ sl rows edge ord _ _ span range run,by omega⟩
  | suspended p q s rows gap colors a b span range run =>
    change CandidateFrame table p.origin q.origin s.rows at frame
    obtain ⟨k,u,trace,paid⟩ := issue run (src.slice frame.backing) h
    exact ⟨k,u,.suspended p q s rows gap colors _ _ span range trace,by omega⟩

theorem Charged.project (run : Charged heap loc layout_ route sta mov base validBase table arr c a b
    l r bs ps time kept i work after) :
    Pivot.Forward route sta mov base validBase table arr c a b l r bs ps time kept := by
  cases run with
  | opened p q sl rows edge ord a b span range call => exact .opened _ _ sl rows edge ord _ _ span range call
  | suspended p q s rows gap colors a b span range call =>
    exact .suspended p q s rows gap colors _ _ span range call.project

end Schedule

end DCH.Merger.Physical.PaperReplace.Direct.Junction
