module

public import DCH.Merger.Machine.ScanPivotResume
import Mathlib.Tactic

/-! A forward cell consumes the retained results of its openings. Phase I threads the same boundary guards, continuation slots, publication packets and cost through the entire archived site pass. -/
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


local notation "Old" => SiteEnd S V G

inductive Forward (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (tab : CandidateTable S)
    (arr : ColumnArray D) :
    {p q : Old} → StoredCell p q → Updated T U G p → Updated T U G q →
    Option PhaseRef → Option PhaseRef → List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Prop
  | opened (p q : Old) (s : Slice Input) (rows edge ord) (a : Updated T U G p) (b : Updated T U G q)
      (span : a.current.point.1≤b.current.point.1)
      (range : GuardedArray arr a.current.point.1 b.current.point.1)
      (run : Opening route sta mov base valid tab a.current.point b.current.point s
        (.init arr sorted _ _ span range) l r bs ps time kept) :
    Forward route sta mov base valid tab arr (.opened p q s rows edge ord) a b l r bs ps
      (alignmentWork arr a.current.point.1 b.current.point.1+time) kept
  | suspended (p q : PointCertificate S V G) (s : PayloadState S) (rows gap colors)
      (a : Former p T U G) (b : Former q T U G)
      (span : a.endpoint.point.1≤b.endpoint.point.1)
      (range : GuardedArray arr a.endpoint.point.1 b.endpoint.point.1)
      (run : Resume route sta mov base valid tab s a b (.init arr sorted _ _ span range)
        l r bs ps time kept) :
    Forward route sta mov base valid tab arr (.suspended p q s rows gap colors) (.selected p a) (.selected q b)
      l r bs ps (alignmentWork arr a.endpoint.point.1 b.endpoint.point.1+time) kept

def dispatch {p q : Old} (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (arr : ColumnArray D) (c : Historical.Cell table p q) (l r : Option PhaseRef)
    (bs : List (SiteBand S T G)) (ps : List SourcePacket) (time : ℕ) (kept : List SearchSlot) : Prop :=
  match p,q,c with
  | _,_,.forward _ _ rec_ .. =>
    ∃a b,Forward route sta mov base valid table arr rec_.cell a b l r bs ps time kept
  | _,_,.reverse .. => ps=[.reverse l r] ∧ time=8 ∧ kept=[]

inductive Traversal (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (table : CandidateTable S) : {p q : Old} → Sites table p q → ColumnArray D →
      Option PhaseRef → List StationSeed → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Prop
  | done (p : Old) (arr : ColumnArray D) (left : Option PhaseRef) :
      Traversal route sta mov base valid table (.done p) arr left [] left [] [] 1 []
  | step {p q r : Old} {c : Historical.Cell table p q} {s : Sites table q r}
      {mid : Option PhaseRef} (arr : ColumnArray D) (seed : StationSeed) (origin : seed.origin=q.point)
      (pick : route.reuse sta mov arr seed=some mid)
      (head : dispatch route sta mov base valid (arr.align q.point.1).1 c left mid headBands front m first)
      (tail : Traversal route sta mov base valid table s (arr.align q.point.1).2.1 mid inputs last
        tailBands back n lastSlots) :
      Traversal route sta mov base valid table (.step c s) arr left (seed::inputs) last
        (headBands++tailBands) (front++back) ((arr.align q.point.1).2.2.2+m+n+37) (first++lastSlots)

variable {a b : Point} {sl : Slice (SiteInput S)}
  {o : AlignedArray (UpperChain (discretize T G)) a.1 b.1} {l r : Option PhaseRef}
  {bs : List (SiteBand S T G)} {ps : List SourcePacket} {t : ℕ} {kept : List SearchSlot}
  {arr : ColumnArray (UpperChain (discretize T G))}


theorem forward_iff {p q : SiteEnd S V G} {s : StoredCell p q}
    {u : Updated T (discretize T G) G p} {v : Updated T (discretize T G) G q} :
    ForwardCallTape route sta mov base validBase table arr s u v l r bs ps t kept ↔
    Forward route sta mov base validBase table arr s u v l r bs ps t kept := by
  constructor <;> intro run
  · cases run with
    | opened p q s rows edge ord a b span range exec =>
      exact .opened p q s rows edge ord _ _ span range (opening_iff.mp exec)
    | suspended p q s rows gap colors a b span range exec =>
      exact .suspended p q s rows gap colors _ _ span range (resume_iff.mp exec)
  · cases run with
    | opened p q s rows edge ord a b span range exec =>
      exact .opened p q s rows edge ord _ _ span range (opening_iff.mpr exec)
    | suspended p q s rows gap colors a b span range exec =>
      exact .suspended p q s rows gap colors _ _ span range (resume_iff.mpr exec)

theorem dispatch_iff {p q : SiteEnd S V G} {c : Historical.Cell table p q} :
    stepReadTape route sta mov base validBase arr c l r bs ps t kept ↔
    dispatch route sta mov base validBase arr c l r bs ps t kept := by
  cases c with
  | forward => exact exists_congr fun _ => exists_congr fun _ => forward_iff
  | reverse => exact Iff.rfl

theorem traversal_iff {p q : SiteEnd S V G} {s : Sites table p q} {seeds : List StationSeed} :
    PassReadTape route sta mov base validBase table s arr l seeds r bs ps t kept ↔
    Traversal route sta mov base validBase table s arr l seeds r bs ps t kept := by
  constructor <;> intro run
  · induction run with
    | done p arr left => exact .done p arr left
    | step arr seed origin pick head _ ih => exact .step arr seed origin pick (dispatch_iff.mp head) ih
  · induction run with
    | done p arr left => exact .done p arr left
    | step arr seed origin pick head _ ih => exact .step arr seed origin pick (dispatch_iff.mpr head) ih

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
