module

public import DCH.Merger.VerticalContact
public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanCellCall

/-! Read an old endpoint from its archived handle. A selected vertex
carries its stationary slot. An equality carries the stationary edge
index. If the equality survives, the new other edge comes from the
vertical split, so no second coordinate search is needed. -/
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

structure StationSeed where
  origin : Point
  index : ℕ
  vertex : Bool

def StationSeed.Valid (s : StationSeed) (p : Old) : Prop :=
  s.origin=p.point ∧ match p with
    | .selected c => s.vertex=true ∧ ∃h:s.index<(UpperChain S).length,c.origin=(UpperChain S)[s.index]
    | .equality e => s.vertex=false ∧ ∃h:s.index<(UpperChain S).length,(edgeAt (UpperChain S) s.index h).On e.point

def Router.reuse (r : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (arr : ColumnArray D) (s : StationSeed) :
    Option (Option PhaseRef) := do
  if (arr.vertical s.origin.1).2<s.origin.2 then return none
  if s.vertex then return some (← r.choose s.index)
  let first ← sta.data[s.index]?
  let second ← mov.aligned arr s.origin.1
  return some (← r.cross (some s.origin) (some (first,second)))

/-- The comparison, two reads and forwarding of the contact fit in
a constant-size record. The rank search in `reuse` is charged once by
`align` at this boundary. -/
theorem reuse_exact (fit : fits_) (model : RoofSite S T U G route.lo route.hi)
    (u : Updated T U G p) {s : StationSeed} (seed : s.Valid p)
    (loc : p.point.1∈Set.Icc route.lo route.hi) (valid : arr.Valid p.point.1) :
    route.reuse sta mov arr s=some (entryRef value u.current) := by
  have on_ := arr.vertical_on sorted valid (model.span loc)
  have height := ((graph_roof sorted _).mp on_).2
  rw [arr.vertical_x] at height
  unfold Router.reuse
  rw [seed.1,height]
  cases u with
  | selected c f =>
    obtain ⟨kind,h,orig⟩ := seed.2
    cases f with
    | inverted inv =>
      simp only [SiteEnd.point,inv,↓reduceIte]
      rfl
    | retains b same =>
      have got := fit.pivot b _ h (same.symm.trans orig)
      have inside := b.inside
      rw [←model.clipped] at inside
      have less := (interior_iff_roof.mp inside).2
      simp only [SiteEnd.point,same,less.not_gt,kind,got,↓reduceIte]
      rfl
  | lost e inv =>
    simp only [SiteEnd.point,inv,↓reduceIte]
    rfl
  | equality e g same =>
    obtain ⟨kind,h,through⟩ := seed.2
    change e.point.1∈Set.Icc route.lo route.hi at loc
    change arr.Valid e.point.1 at valid
    rw [←same] at loc valid through
    have level := model.frontier_height g.facing loc
    obtain ⟨mv,found,hit⟩ := mov.aligned_at arr sorted valid (model.span loc) level
    have st : sta.At g.point (sta.atEdge s.index h) := ⟨_,h,through,rfl⟩
    have get : sta.data[s.index]?=some (sta.atEdge s.index h) :=
      Array.getElem?_eq_getElem (by rw [sta.size];exact h)
    have read_ := fit.found g loc _ ⟨_,_,rfl,st,hit⟩
    simp only [SiteEnd.point,←same,level.symm,lt_self_iff_false,kind,Bool.false_eq_true,↓reduceIte,get,found]
    change (route.cross (some g.point) (some (sta.atEdge s.index h,mv))).bind _=_
    rw [read_]
    rfl

end DCH.Merger.Physical.PaperReplace.EqualityIndex
