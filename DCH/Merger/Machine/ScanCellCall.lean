module

public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanResumeCost

/-! Dispatch a forward archived cell. Acquire its two outer
ranks in the current slice, then run either the old suspended splitter
or its opened version. Both return packets with actual ports. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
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
variable {p q : SiteEnd S V G} {a : Updated T (discretize T G) G p} {b : Updated T (discretize T G) G q}
  {bands : List (SiteBand S T G)} {z : Expenses}
  {arr : ColumnArray (UpperChain (discretize T G))}

def GuardedArray (c : ColumnArray D) (l h : ℝ) := ∀x∈Set.Icc l h,c.Valid x

/-- Both endpoint ranks are charged even if one was also computed by
the parent split. All later child ranges use shared cuts. -/
inductive ForwardCall (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (tab : CandidateTable S)
    (arr : ColumnArray D) :
    {p q : Old} → StoredCell p q → Updated T U G p → Updated T U G q →
    Option PhaseRef → Option PhaseRef → List (SiteBand S T G) → List SourcePacket → ℕ → Prop
  | opened (p q : Old) (s : Slice Input) (rows edge ord) (a : Updated T U G p) (b : Updated T U G q)
      (span : a.current.point.1≤b.current.point.1)
      (range : GuardedArray arr a.current.point.1 b.current.point.1)
      (run : OpenCall route sta mov base valid tab a.current.point b.current.point s
        (.init arr sorted _ _ span range) l r bs ps time) :
    ForwardCall route sta mov base valid tab arr (.opened p q s rows edge ord) a b l r bs ps
      (alignmentWork arr a.current.point.1 b.current.point.1+time)
  | suspended (p q : PointCertificate S V G) (s : PayloadState S) (rows gap colors)
      (a : Former p T U G) (b : Former q T U G)
      (span : a.endpoint.point.1≤b.endpoint.point.1)
      (range : GuardedArray arr a.endpoint.point.1 b.endpoint.point.1)
      (run : ResumeCall route sta mov base valid tab s a b (.init arr sorted _ _ span range)
        l r bs ps time) :
    ForwardCall route sta mov base valid tab arr (.suspended p q s rows gap colors) (.selected p a) (.selected q b)
      l r bs ps (alignmentWork arr a.endpoint.point.1 b.endpoint.point.1+time)

theorem forward_call (fit : fits_) (valid : ∀x,base.Valid x)
    {c : StoredCell p q} {u : StoredCellRun W c a b bands}
    (paid : CellExpenses W u z) (framed : c.Framed table) (ok : GuardedArray arr p.point.1 q.point.1)
    (low : route.lo≤p.point.1) (high : q.point.1≤route.hi)
    (dom : ∀x∈Set.Icc route.lo route.hi,Spans D x) :
    ∃t, ForwardCall route sta mov base valid table arr c a b
      (entryRef value a.current) (entryRef value b.current) bands (bands.map (packetBand value)) t ∧
      t≤frontWork z+3*SplitArray.potential arr.keys.size+34 := by
  have width := c.order
  cases paid with
  | opened p q s rows edge ord a b r ex =>
    rw [←a.point,←b.point] at width ok
    have pos : SliceRows a.current.point b.current.point s := by rwa [a.point,b.point]
    have f : CandidateFrame table a.current.point b.current.point s := by rw [a.point,b.point];exact framed
    obtain ⟨t,run,charge⟩ := open_call fit valid ex pos f (.init arr sorted _ _ width ok)
      (by rwa [a.point]) (by rwa [b.point])
    have bound := alignment_cost arr a.current.point.1 b.current.point.1
    change t≤frontWork _+SplitArray.potential arr.keys.size+13 at charge
    exact ⟨_,.opened p q s rows edge ord a b width ok run,by omega⟩
  | suspended p q s rows gap colors a b r ex =>
    change GuardedArray arr p.origin.1 q.origin.1 at ok
    change p.origin.1≤q.origin.1 at width
    rw [←a.point_eq,←b.point_eq] at width ok
    have pos : SliceRows a.endpoint.point b.endpoint.point s.rows := by rwa [a.point_eq,b.point_eq]
    have f : CandidateFrame table a.endpoint.point b.endpoint.point s.rows := by rw [a.point_eq,b.point_eq];exact framed
    obtain ⟨t,run,charge⟩ := resume_call fit valid ex pos f (.init arr sorted _ _ width ok)
      (by rw [a.point_eq];exact low) (by rw [b.point_eq];exact high) dom
    have bound := alignment_cost arr a.endpoint.point.1 b.endpoint.point.1
    change t≤frontWork _+SplitArray.potential arr.keys.size+13 at charge
    exact ⟨_,.suspended p q s rows gap colors a b width ok run,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
