module

public import DCH.Merger.Machine.ScanPivotPaidResume
import Mathlib.Tactic

/-! Reusing a cell takes its existing linked cursor if both guards survive, and takes its existing endpoint fingers for an open cell. Dropping the suspended progress of an opened handle consumes no supplementary credit. -/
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
variable {src dst : SiteEnd S V G}

def ends (x : Task L s) : Open L s.rows :=
  match x with
  | .empty zero => .empty zero
  | .live v z => .live v z.ends

def Handle (L : FingerTree.Layout t) {p q : Old} : StoredCell p q → Type
  | .opened _ _ sl .. => Open L sl
  | .suspended _ _ s .. => Task L s

def stocked : {p q : Old} → (c : StoredCell p q) → Handle L c → ℕ → Prop
  | _,_,.opened ..,_,_ => True
  | _,_,.suspended _ _ s ..,x,before => Nonempty (History s) ∧ deposit (L:=L) (s:=s) x≤before

def reuse (arc : Archived table src dst) (x : Task L arc.saved) : Handle L arc.cell := by
  cases src <;> cases dst <;> first | exact x | exact ends x

theorem stocked_reuse (arc : Archived table src dst) (x : Task L arc.saved)
    (h : Nonempty (History arc.saved)) : stocked (L:=L) arc.cell (reuse arc x) (deposit x) := by
  cases src <;> cases dst <;> first | exact ⟨h,le_rfl⟩ | trivial

inductive ForwardRun (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (tab : CandidateTable S)
    (arr : ColumnArray D) :
    {p q : Old} → (c : StoredCell p q) → Handle L c → Updated T U G p → Updated T U G q →
    Option PhaseRef → Option PhaseRef → List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → ℕ → Prop
  | opened (p q : Old) (s : Slice Input) {tips : Open L s} (rows edge ord) (a : Updated T U G p) (b : Updated T U G q)
      (span : a.current.point.1≤b.current.point.1)
      (range : GuardedArray arr a.current.point.1 b.current.point.1)
      (run : OpenRun ports load route sta mov base valid tab a.current.point b.current.point s tips
        (.init arr sorted _ _ span range) l r bs ps time kept after) :
    ForwardRun ports load route sta mov base valid tab arr (.opened p q s rows edge ord) tips a b l r bs ps
      (alignmentWork arr a.current.point.1 b.current.point.1+time) kept after
  | suspended (p q : PointCertificate S V G) (s : PayloadState S) {held : Task L s} (rows gap colors)
      (a : Former p T U G) (b : Former q T U G)
      (span : a.endpoint.point.1≤b.endpoint.point.1)
      (range : GuardedArray arr a.endpoint.point.1 b.endpoint.point.1)
      (run : ResumeRun ports load route sta mov base valid tab s held a b (.init arr sorted _ _ span range)
        l r bs ps time kept after) :
    ForwardRun ports load route sta mov base valid tab arr (.suspended p q s rows gap colors) held (.selected p a) (.selected q b)
      l r bs ps (alignmentWork arr a.endpoint.point.1 b.endpoint.point.1+time) kept after


variable   {c : StoredCell src dst} {a : Updated T (discretize T G) G src} {b : Updated T (discretize T G) G dst}
  {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket} {time : ℕ}
  {kept : List SearchSlot} {arr : ColumnArray (UpperChain (discretize T G))}
  {ports : ProbeTree.Interval.Ports L} {work after before : ℕ}

theorem ForwardRun.book {handle : Handle L c}
    (run : ForwardRun ports load route sta mov base validBase table arr c handle a b l r bs ps work kept after) :
    Book table L kept after := by
  cases run with
  | opened _ _ _ _ _ _ _ _ _ _ step => exact step.book
  | suspended _ _ _ _ _ _ _ _ _ _ step => exact step.book

theorem forward (run : Forward route sta mov base validBase table arr c a b l r bs ps time kept)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (store : Resident table route L load) (frame : c.Framed table) (x : Handle L c)
    (h : stocked (L:=L) c x before) :
    ∃work after,ForwardRun ports load route sta mov base validBase table arr c x a b l r bs ps work kept after ∧
      work+after≤before+6000*time := by
  cases run with
  | opened p q sl rows edge ord a b span range start =>
    change CandidateFrame table src.point dst.point sl at frame
    obtain ⟨_,_,go,paid⟩ := opening start keys ports (store sl frame.backing) x
    exact ⟨_,_,.opened src dst sl rows edge ord _ _ span range go,by omega⟩
  | suspended p q s rows gap colors a b span range start =>
    change CandidateFrame table p.origin q.origin s.rows at frame
    change Nonempty (History s) ∧ deposit (L:=L) (s:=s) x≤before at h
    obtain ⟨_,_,go,paid⟩ := resume start keys ports (store s.rows frame.backing) x h.1.some
    exact ⟨_,_,.suspended p q s rows gap colors _ _ span range go,by omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
