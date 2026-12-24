module

public import DCH.Merger.Machine.ScanPivotPaidPass
import Mathlib.Tactic

/-! The entry column-alignment cost also fits the phase work account. The split pieces partition the initial keys and the existing proof pays the sum of their potentials, including the final piece. -/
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

theorem log_half (n : ℕ) : 2*n.log2≤n := by
  have step : ∀m : ℕ, 2*m≤2^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ => omega
  by_cases zero : n=0
  · subst n;decide
  exact (step _).trans (Nat.log2_self_le zero)

theorem potential_size (n : ℕ) : 3*n≤2*SplitArray.potential n := by
  have := log_half n
  unfold SplitArray.potential
  omega

theorem columns {xs : List Point} (arr : ColumnArray xs) (cuts : List ℝ) :
    let view := arr.splitSites cuts
    3*arr.keys.size≤2*((view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+
        SplitArray.potential view.last.keys.size) := by
  induction cuts generalizing arr with
  | nil =>
    simp only [ColumnArray.splitSites,List.map_nil,List.sum_nil,Nat.zero_add]
    exact potential_size _
  | cons c cuts ih =>
    have left := potential_size (arr.left c).keys.size
    have right := ih (arr.right c)
    have widths : (arr.left c).keys.size+(arr.right c).keys.size=arr.keys.size := by
      obtain ⟨lo,hi⟩ := arr.keys.split_sizes c
      have := arr.keys.rank_le c
      change (arr.keys.split c).1.size+(arr.keys.split c).2.1.size=_
      omega
    simp only [ColumnArray.splitSites,ColumnArray.align_spec,List.map_cons,List.sum_cons] at ⊢
    dsimp only at right ⊢
    omega

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}

theorem columns_paid (stream : PhaseStream patch arr work) : SplitArray.potential arr.keys.size≤2*work := by
  have cost := stream.firstWork
  have lim := columns arr part.live.cuts
  dsimp only at cost lim
  have bound : SplitArray.potential arr.keys.size≤3*arr.keys.size := by unfold SplitArray.potential;omega
  omega

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
