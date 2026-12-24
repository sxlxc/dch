module

public import DCH.Merger.ReestablishPublicationWork
public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanCellCost

/-! Thread both returned boundary references through the actual
site pass in their archive order. Use the split costs and remaining
left-view credits of that same pass. -/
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

variable {es : List (PhaseEvent S T G)} {s : Sites table p q} {seeds : List StationSeed}
local notation "Node" => Historical.Cell table

/-- Each step advances one archive link, aligns the new opposite
view, classifies the next guard, sends the left view to its old cell
and recurses on the right view. The two children share the classified
guard. The constant includes the two output concatenation links. -/
inductive PassRead (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (table : CandidateTable S) : {p q : Old} → Sites table p q → ColumnArray D →
      Option PhaseRef → List StationSeed → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → Prop
  | done (p : Old) (arr : ColumnArray D) (left : Option PhaseRef) :
      PassRead route sta mov base valid table (.done p) arr left [] left [] [] 1
  | step {p q r : Old} {c : Historical.Cell table p q} {s : Sites table q r}
      {mid : Option PhaseRef} (arr : ColumnArray D) (seed : StationSeed) (origin : seed.origin=q.point)
      (pick : route.reuse sta mov arr seed=some mid)
      (head : stepRead route sta mov base valid (arr.align q.point.1).1 c left mid headBands front m)
      (tail : PassRead route sta mov base valid table s (arr.align q.point.1).2.1 mid inputs last
        tailBands back n) :
      PassRead route sta mov base valid table (.step c s) arr left (seed::inputs) last
        (headBands++tailBands) (front++back) ((arr.align q.point.1).2.2.2+m+n+37)

def passAllowance (s : Sites table p q) (arr : ColumnArray D) (z : Expenses) : ℕ :=
  let view := arr.splitSites s.cuts
  view.work+3*(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+
    60*spent z+380*s.cuts.length+1

theorem pass_read (fit : fits_) (valid : ∀x,base.Valid x)
    {pass : Pass W s a arr bands} (record : Account W pass z es)
    (pop : List.Forall₂ StationSeed.Valid seeds s.records)
    (ok : GuardedArray arr p.point.1 q.point.1) (low : route.lo≤p.point.1) (high : q.point.1≤route.hi)
    (model : RoofSite S T U G route.lo route.hi) :
    ∃ (last : Updated T U G q) (time : ℕ),
      PassRead route sta mov base valid table s arr (entryRef value a.current) seeds
        (entryRef value last.current) bands (bands.map (packetBand value)) time ∧
      time≤passAllowance s arr z := by
  induction record generalizing seeds with
  | done p a arr =>
    cases pop
    exact ⟨a,1,.done p arr _,by simp [passAllowance,ColumnArray.splitSites,Sites.cuts,spent]⟩
  | @step F Back j xs k ys p q r c tail arr a b compared first rest headCost tailCost ih =>
    cases pop with
    | @cons seed _ restSeeds _ useSeed useTail =>
      have loc : q.point.1∈Set.Icc p.point.1 r.point.1 := ⟨c.width.le,tail.order⟩
      have lo := low.trans loc.1
      have hi := loc.2.trans high
      have at_ := ok _ loc
      have pick := reuse_exact fit model b useSeed ⟨lo,hi⟩ at_
      have av : GuardedArray (arr.align q.point.1).1 p.point.1 q.point.1 :=
        fun x h => arr.valid_left at_ (ok _ ⟨h.1,h.2.trans loc.2⟩) h.2
      have bv : GuardedArray (arr.align q.point.1).2.1 q.point.1 r.point.1 :=
        fun x h => arr.valid_right at_ (ok _ ⟨loc.1.trans h.1,h.2⟩) h.1
      obtain ⟨m,front,paid⟩ := step_read fit valid headCost av low hi model
      obtain ⟨last,n,back,paid'⟩ := ih useTail bv lo high
      rw [List.map_append]
      refine ⟨last,_,.step arr seed useSeed.1 pick front back,?_⟩
      simp only [passAllowance,Sites.cuts,ColumnArray.splitSites,ColumnArray.align_spec,
        List.map_cons,List.sum_cons,List.length_cons,spent,Expenses.join] at paid paid' ⊢
      omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
