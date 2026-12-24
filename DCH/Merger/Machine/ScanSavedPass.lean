module

public import DCH.Merger.Machine.ScanSavedCell
import Mathlib.Tactic

/-! A single ordered tape supports every admissible choice of later router,
source tapes and station seeds, including the local projected router. -/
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

def PassTape (s : Sites table p q) (a : Updated T U G p) (arr : ColumnArray D)
    (bands : List (SiteBand S T G)) (z : Expenses) (kept : List SearchSlot) : Prop :=
  ∀ {sta : EdgeTape (UpperChain S) EdgeLabels} {mov : EdgeTape D EdgeLabels}
      {value : End → PhaseRef} {route : Router} {base : ColumnArray (UpperChain S)} {seeds : List StationSeed},
      route.Fits sta mov value → ∀valid : ∀x,base.Valid x,
      List.Forall₂ StationSeed.Valid seeds s.records →
      GuardedArray arr p.point.1 q.point.1 → route.lo≤p.point.1 → q.point.1≤route.hi →
      RoofSite S T U G route.lo route.hi →
      ∃ (last : Updated T U G q) (time : ℕ),
        PassReadTape route sta mov base valid table s arr (entryRef value a.current) seeds
          (entryRef value last.current) bands (bands.map (packetBand value)) time kept ∧
        time≤passAllowance s arr z

theorem pass_read_tape {pass : Pass W s a arr bands} (record : Account W pass z es) :
    ∃kept,SavedTape table bands z.saved kept ∧ PassTape s a arr bands z kept := by
  induction record with
  | done p a arr =>
    refine ⟨[],⟨.nil,rfl⟩,?_⟩
    intro sta mov value route base seeds fit valid pop ok low high model
    cases pop
    exact ⟨a,1,.done p arr _,by simp [passAllowance,ColumnArray.splitSites,Sites.cuts,spent]⟩
  | @step F Back j xs k ys p q r c tail arr a b compared first rest headCost tailCost ih =>
    obtain ⟨writes,headLedger,one⟩ := step_read_tape (arr:=(arr.align q.point.1).1) headCost
    obtain ⟨later,tailLedger,two⟩ := ih
    refine ⟨_,headLedger.append tailLedger,?_⟩
    intro sta mov value route base seeds fit valid pop ok low high model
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
      obtain ⟨m,front,paid⟩ := one fit valid av low hi model
      obtain ⟨last,n,back,paid'⟩ := two fit valid useTail bv lo high model
      rw [List.map_append]
      refine ⟨last,_,.step arr seed useSeed.1 pick front back,?_⟩
      simp only [passAllowance,Sites.cuts,ColumnArray.splitSites,ColumnArray.align_spec,
        List.map_cons,List.sum_cons,List.length_cons,spent,Expenses.join] at paid paid' ⊢
      omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
