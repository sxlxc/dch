module

public import DCH.Merger.Machine.ScanPivotPop
import Mathlib.Tactic

/-! Execute the exact inversion trimming loop from the live level-zero fingers. Every paid round tests an endpoint and follows at most one link. -/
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


inductive Clip (t : FingerTree.Links ι ℕ) (load : ι → Candidate S) (dir : TrimSide) (cut : ℝ) :
    Option (ι × ι) → Option (ι × ι) → ℕ → Prop
  | empty : Clip t load dir cut none none 1
  | keep {a b v tag}
      (read : load (match dir with | .low => a | .high => b)=.real v tag)
      (ok : dir.ok cut v.p.1) : Clip t load dir cut (some (a,b)) (some (a,b)) 1
  | pop {a b v tag next after k}
      (read : load (match dir with | .low => a | .high => b)=.real v tag)
      (no : ¬dir.ok cut v.p.1) (step : Pop dir t (some (a,b)) next)
      (tail : Clip t load dir cut next after k) :
      Clip t load dir cut (some (a,b)) after (k+1)

theorem trim {sl : Slice (SiteInput S)} (keys : Ranked L) (dir : TrimSide) (cut : ℝ) (x : Open L sl)
    (idx : Indexed route L load sl) :
    let z := trimSlice dir cut sl
    ∃y : Open L z.1,Clip t load dir cut x.tips y.tips z.2 ∧ Indexed route L load z.1 ∧
      z.2+y.start.credit≤x.start.credit+3*z.2 := by
  rw [trimSlice]
  split
  next ne =>
    obtain ⟨a,b,tag,head,read⟩ := end_read idx dir x ne
    split
    next keep =>
      dsimp only
      exact ⟨x,by rw [head];cases dir <;> exact .keep read keep,idx,by omega⟩
    next remove =>
      obtain ⟨next,links⟩ := pop keys dir x ne
      have smaller : Indexed route L load (dir.shorten sl ne) := by
        cases dir with
        | low => exact idx.sub ne le_rfl
        | high => exact idx.sub (Nat.zero_le _) (Nat.sub_le _ _)
      obtain ⟨y,tail,res,price⟩ := trim keys dir cut next smaller
      rw [head] at links
      dsimp only
      refine ⟨y,by rw [head];cases dir <;> exact .pop read remove links tail,res,?_⟩
      rw [Open.price] at price ⊢
      have sz := dir.shorten_size sl ne
      have delta := SplitArray.delete_credit ne
      rw [show sl.size-1=(dir.shorten sl ne).size by omega] at delta
      simp only [Open.price,bank] at price ⊢
      omega
  next empty =>
    dsimp only
    cases x with
    | empty z => exact ⟨.empty z,.empty,idx,by simp [Open.price];omega⟩
    | live v e => have := v.positive;unfold Slice.size at empty;omega
termination_by sl.size
decreasing_by have := dir.shorten_size sl (by assumption);omega

end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
