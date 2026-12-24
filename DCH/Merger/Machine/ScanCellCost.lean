module

public import DCH.Merger.ReestablishPublicationWork
public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanStationSeed

/-! One cell of the archived pass, including a reversed interval
whose two old contacts may both be lost. Count visits at open ends and
all internal nodes of the splitter using this cell's actual searches. -/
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
def stepRead {p q : Old} (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (arr : ColumnArray D) (c : Historical.Cell table p q) (l r : Option PhaseRef)
    (bs : List (SiteBand S T G)) (ps : List SourcePacket) (time : ℕ) : Prop :=
  match p,q,c with
  | _,_,.forward _ _ rec_ .. =>
    ∃a b,ForwardCall route sta mov base valid table arr rec_.cell a b l r bs ps time
  | _,_,.reverse .. => ps=[.reverse l r] ∧ time=8

variable {p q : SiteEnd S V G} {a : Updated T (discretize T G) G p} {b : Updated T (discretize T G) G q}
  {bands : List (SiteBand S T G)} {z : Expenses}
  {arr : ColumnArray (UpperChain (discretize T G))}

variable {es : List (PhaseEvent S T G)} {s : Sites table p q} {seeds : List StationSeed}
local notation "Node" => Historical.Cell table

private theorem scan_count {c : StoredCell p q} {run : StoredCellRun W c a b bands}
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

def spent (z : Expenses) := z.rounds+z.visits+z.rayWork

theorem step_read (fit : fits_) (valid : ∀x,base.Valid x)
    {c : Node p q} {run : Historical.Step W c a b bands} (ex : CellCost W run z es)
    (ok : GuardedArray arr p.point.1 q.point.1) (low : route.lo≤p.point.1) (high : q.point.1≤route.hi)
    (model : RoofSite S T U G route.lo route.hi) :
    ∃time, stepRead route sta mov base valid arr c (entryRef value a.current) (entryRef value b.current)
      bands (bands.map (packetBand value)) time ∧
      time≤60*spent z+3*SplitArray.potential arr.keys.size+343 := by
  cases ex with
  | reverse e f width prior a b =>
    refine ⟨8,⟨?_,rfl⟩,by omega⟩
    cases a <;> cases b <;> rfl
  | forward p q cell sound width a b run z es expenses log count rays recorded =>
    have scans := scan_count expenses
    have work := (measured_events _ _ log.realized).trans_eq rays
    obtain ⟨time,run',bound⟩ := forward_call fit valid expenses cell.cell_framed ok low high
      (fun _ h => model.span h)
    refine ⟨time,⟨a,b,run'⟩,?_⟩
    unfold frontWork at bound
    unfold spent
    omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
