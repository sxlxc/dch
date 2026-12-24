module

public import DCH.Merger.Machine.ScanPivotPass
public import DCH.Merger.Machine.ScanSavedPass
import Mathlib.Tactic

/-! The universal continuation tape now uses the terminating inspection of every accepted splitter query. The original pass allowance applies to the identical stored bands and slot list. -/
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
variable {p q : SiteEnd S V G} {a : Updated T (discretize T G) G p} {b : Updated T (discretize T G) G q}
  {bands : List (SiteBand S T G)} {z : Expenses}
  {arr : ColumnArray (UpperChain (discretize T G))}

variable {es : List (PhaseEvent S T G)} {s : Sites table p q} {seeds : List StationSeed}

def Tape (s : Sites table p q) (a : Updated T U G p) (arr : ColumnArray D)
    (bands : List (SiteBand S T G)) (z : Expenses) (kept : List SearchSlot) : Prop :=
  ∀ {sta : EdgeTape (UpperChain S) EdgeLabels} {mov : EdgeTape D EdgeLabels}
      {value : End → PhaseRef} {route : Router} {base : ColumnArray (UpperChain S)} {seeds : List StationSeed},
      route.Fits sta mov value → ∀valid : ∀x,base.Valid x,
      List.Forall₂ StationSeed.Valid seeds s.records →
      GuardedArray arr p.point.1 q.point.1 → route.lo≤p.point.1 → q.point.1≤route.hi →
      RoofSite S T U G route.lo route.hi →
      ∃ (last : Updated T U G q) (time : ℕ),
        Traversal route sta mov base valid table s arr (entryRef value a.current) seeds
          (entryRef value last.current) bands (bands.map (packetBand value)) time kept ∧
        time≤passAllowance s arr z


theorem tape_iff {kept : List SearchSlot} :
    PassTape s a arr bands z kept ↔ Tape s a arr bands z kept := by
  constructor <;> intro run sta mov value route base seeds fit valid pop ok low high model
  · obtain ⟨last,t,pass,paid⟩ := run fit valid pop ok low high model
    exact ⟨last,t,traversal_iff.mp pass,paid⟩
  · obtain ⟨last,t,pass,paid⟩ := run fit valid pop ok low high model
    exact ⟨last,t,traversal_iff.mpr pass,paid⟩

theorem tape_exists {pass : Pass W s a arr bands} (record : Account W pass z es) :
    ∃kept,SavedTape table bands z.saved kept ∧ Tape s a arr bands z kept := by
  obtain ⟨kept,stored,trace⟩ := pass_read_tape record
  exact ⟨kept,stored,tape_iff.mp trace⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
