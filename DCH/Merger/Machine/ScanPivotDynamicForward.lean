module

public import DCH.Merger.Machine.ScanPivotDynamicResume
import Mathlib.Tactic

/-! At an equality the current single tower becomes a fresh opening in constant time. Between two selected points resume the precise saved finger, including a joined descriptor. -/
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

inductive Called (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (tab : CandidateTable S)
    (arr : ColumnArray D) :
    {p q : Old} → StoredCell p q → Updated T U G p → Updated T U G q →
    Option PhaseRef → Option PhaseRef → List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Descriptor → List Descriptor → ℕ → ℕ → Prop
  | opened (p q : Old) (s : Slice Input) (rows edge ord) (a : Updated T U G p) (b : Updated T U G q)
      (span : a.current.point.1≤b.current.point.1)
      (range : GuardedArray arr a.current.point.1 b.current.point.1)
      (root : Index)
      (run : Opened heap loc layout_ route sta mov base valid tab a.current.point b.current.point s
        (.init arr sorted _ _ span range) l r bs ps time kept root.tree book k u) :
    Called heap loc layout_ route sta mov base valid tab arr (.opened p q s rows edge ord) a b l r bs ps
      (alignmentWork arr a.current.point.1 b.current.point.1+time) kept (.ordinary root) book k u
  | suspended (p q : PointCertificate S V G) (s : PayloadState S) (rows gap colors)
      (a : Former p T U G) (b : Former q T U G)
      (span : a.endpoint.point.1≤b.endpoint.point.1)
      (range : GuardedArray arr a.endpoint.point.1 b.endpoint.point.1)
      (run : Resumed heap loc layout_ index route sta mov base valid tab s a b (.init arr sorted _ _ span range)
        l r bs ps time kept book k u) :
    Called heap loc layout_ route sta mov base valid tab arr (.suspended p q s rows gap colors) (.selected p a) (.selected q b)
      l r bs ps (alignmentWork arr a.endpoint.point.1 b.endpoint.point.1+time) kept index book k u


variable {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {index : Descriptor} {book : List Descriptor}

variable {p q : SiteEnd S V G} {c : StoredCell p q}
  {a : Updated T (discretize T G) G p} {b : Updated T (discretize T G) G q}


def Assigned (heap : Storage) (tape : List ℕ) {p q : Old} :
    StoredCell p q → Descriptor → ℕ → Prop
  | .opened _ _ sl ..,d,k => ∃z,d=.ordinary z ∧ items z.tree=(segmentOf tape sl).map Ptr.cell ∧
      Dynamic.bank z.tree≤k
  | .suspended _ _ s ..,d,k => Ready heap (segmentOf tape s.rows) s d k

theorem assigned (arc : Archived table p q)
    (h : ExactRoot heap tape (table:=table) ⟨p,q,.payload arc⟩ index before) :
    Assigned heap tape arc.cell index before := by
  cases p <;> cases q
  · cases h.1 with
    | suspended ready => exact ready
    | boundary eq => simp [signal] at eq
  all_goals exact h.open_tree (by simp [Edge,signal])

theorem forward (run : Pivot.Forward route sta mov base validBase table arr c a b l r bs ps time kept)
    (src : Memory heap loc table tape) (frame : c.Framed table) (h : Assigned heap tape c index before) :
    ∃book k u,Called heap loc tape route sta mov base validBase table arr c a b l r bs ps time kept index book k u ∧
      Queue heap tape table kept book u ∧ k+u≤before+20068*time := by
  cases run with
  | opened p q sl rows edge ord a b span range run =>
    obtain ⟨z,rfl,seq,price⟩ := h
    obtain ⟨_,_,_,call,saved,fee⟩ := opened src run seq
    exact ⟨_,_,_,.opened _ _ sl rows edge ord _ _ span range z call,saved,by omega⟩
  | suspended p q s rows gap colors a b span range run =>
    change CandidateFrame table p.origin q.origin s.rows at frame
    obtain ⟨_,_,_,trace,saved,paid⟩ := resumed run src (src.slice frame.backing) h
    exact ⟨_,_,_,.suspended p q s rows gap colors _ _ span range trace,saved,by omega⟩

theorem Called.project (run : Called heap loc layout_ route sta mov base validBase table arr c a b
    l r bs ps time kept index book work after) :
    Pivot.Forward route sta mov base validBase table arr c a b l r bs ps time kept := by
  cases run with
  | opened p q sl rows edge ord a b span range _ call => exact .opened _ _ sl rows edge ord _ _ span range call.project
  | suspended p q s rows gap colors a b span range call =>
    exact .suspended p q s rows gap colors _ _ span range call.project

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
