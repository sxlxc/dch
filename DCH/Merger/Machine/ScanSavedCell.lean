module

public import DCH.Merger.Machine.ScanSavedResume
import Mathlib.Tactic

/-! The charged pass keeps a token precisely when its splitter pauses.
A reversed cell emits one packet and no forward token. -/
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

theorem forward_call_tape {c : StoredCell p q} {u : StoredCellRun W c a b bands}
    (paid : CellExpenses W u z) (framed : c.Framed table) :
    ∃kept,SavedTape table bands z.saved kept ∧
      ∀ {sta : EdgeTape (UpperChain S) EdgeLabels} {mov : EdgeTape D EdgeLabels}
      {value : End → PhaseRef} {route : Router} {base : ColumnArray (UpperChain S)},
      route.Fits sta mov value → ∀valid : ∀x,base.Valid x,
      GuardedArray arr p.point.1 q.point.1 → route.lo≤p.point.1 → q.point.1≤route.hi →
      (∀x∈Set.Icc route.lo route.hi,Spans D x) →
      ∃t, ForwardCallTape route sta mov base valid table arr c a b
        (entryRef value a.current) (entryRef value b.current) bands (bands.map (packetBand value)) t kept ∧
        t≤frontWork z+3*SplitArray.potential arr.keys.size+34 := by
  have width := c.order
  cases paid with
  | opened p q s rows edge ord a b r ex =>
    have pos : SliceRows a.current.point b.current.point s := by rwa [a.point,b.point]
    have f : CandidateFrame table a.current.point b.current.point s := by rw [a.point,b.point];exact framed
    obtain ⟨kept,saved,call⟩ := open_call_tape ex pos f
    refine ⟨kept,saved,?_⟩
    intro sta mov value route base fit valid ok low high dom
    rw [←a.point,←b.point] at width ok
    obtain ⟨t,run,charge⟩ := call fit valid (.init arr sorted _ _ width ok)
      (by rwa [a.point]) (by rwa [b.point])
    have bound := alignment_cost arr a.current.point.1 b.current.point.1
    change t≤frontWork _+SplitArray.potential arr.keys.size+13 at charge
    exact ⟨_,.opened p q s rows edge ord a b width ok run,by omega⟩
  | suspended p q s rows gap colors a b r ex =>
    have pos : SliceRows a.endpoint.point b.endpoint.point s.rows := by rwa [a.point_eq,b.point_eq]
    have f : CandidateFrame table a.endpoint.point b.endpoint.point s.rows := by rw [a.point_eq,b.point_eq];exact framed
    obtain ⟨kept,saved,call⟩ := resume_call_tape ex pos f
    refine ⟨kept,saved,?_⟩
    intro sta mov value route base fit valid ok low high dom
    change GuardedArray arr p.origin.1 q.origin.1 at ok
    change p.origin.1≤q.origin.1 at width
    rw [←a.point_eq,←b.point_eq] at width ok
    obtain ⟨t,run,charge⟩ := call fit valid (.init arr sorted _ _ width ok)
      (by rw [a.point_eq];exact low) (by rw [b.point_eq];exact high) dom
    have bound := alignment_cost arr a.endpoint.point.1 b.endpoint.point.1
    change t≤frontWork _+SplitArray.potential arr.keys.size+13 at charge
    exact ⟨_,.suspended p q s rows gap colors a b width ok run,by omega⟩

variable {es : List (PhaseEvent S T G)} {s : Sites table p q} {seeds : List StationSeed}
local notation "Node" => Historical.Cell table

private theorem scan_bound {c : StoredCell p q} {run : StoredCellRun W c a b bands}
    (ex : CellExpenses W run z) : z.scans≤4 := by
  have one (i : IE) : i.inversions≤1 := by cases i <;> simp [InitialEnd.inversions]
  cases ex with
  | opened p q s rows edge ord a b r paid =>
    have count := paid.scans_bound
    have := one a.current
    have := one b.current
    omega
  | suspended p q s rows gap colors a b r paid =>
    cases paid with
    | retained => simp
    | @reopened F H m n a b inv o t cl l r left right =>
      have count₁ := left.scans_bound
      have count₂ := right.scans_bound
      have := one a.endpoint
      have := one b.endpoint
      have := one t
      dsimp only [Expenses.reopen,Expenses.join]
      omega


theorem step_read_tape {c : Node p q} {run : Historical.Step W c a b bands} (ex : CellCost W run z es) :
    ∃kept,SavedTape table bands z.saved kept ∧
      ∀ {sta : EdgeTape (UpperChain S) EdgeLabels} {mov : EdgeTape D EdgeLabels}
      {value : End → PhaseRef} {route : Router} {base : ColumnArray (UpperChain S)},
      route.Fits sta mov value → ∀valid : ∀x,base.Valid x,
      GuardedArray arr p.point.1 q.point.1 → route.lo≤p.point.1 → q.point.1≤route.hi →
      RoofSite S T U G route.lo route.hi →
      ∃time, stepReadTape route sta mov base valid arr c (entryRef value a.current)
        (entryRef value b.current) bands (bands.map (packetBand value)) time kept ∧
        time≤60*spent z+3*SplitArray.potential arr.keys.size+343 := by
  cases ex with
  | reverse e f width prior a b =>
    refine ⟨[],⟨.nil,rfl⟩,?_⟩
    intro sta mov value route base fit valid ok low high model
    refine ⟨8,⟨?_,rfl,rfl⟩,by omega⟩
    cases a <;> cases b <;> rfl
  | forward p q cell sound width a b run z es expenses log count rays recorded =>
    have scans := scan_bound expenses
    have work := (measured_events _ _ log.realized).trans_eq rays
    obtain ⟨xs,saved,call⟩ := forward_call_tape (arr:=arr) expenses cell.cell_framed
    refine ⟨xs,saved,?_⟩
    intro sta mov value route base fit valid ok low high model
    obtain ⟨time,run',bound⟩ := call fit valid ok low high (fun _ h => model.span h)
    refine ⟨time,⟨a,b,run'⟩,?_⟩
    unfold frontWork at bound
    unfold spent
    omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
