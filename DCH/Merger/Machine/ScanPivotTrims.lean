module

public import DCH.Merger.Machine.ScanPivotQueue
import Mathlib.Tactic

/-! The inversion trims pop from the two linked ends. Their exact clock includes the final end check, and every retained label is unchanged. -/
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



open OracleArray.ProbeTree

namespace Guards

def addEnd (dir : TrimSide) (v : Candidate S) (xs : List (Candidate S)) : List (Candidate S) :=
  match dir with
  | .low => v::xs
  | .high => xs++[v]

/-- Each pop uses the corresponding endpoint finger and its inward
neighbor. The sequence equations describe the doubly linked contents. -/
inductive Trim (dir : TrimSide) (cut : ℝ) :
    List (Candidate S) → List (Candidate S) → ℕ → Prop
  | empty : Trim dir cut [] [] 1
  | keep {v : SiteInput S} {tag xs} (ok : dir.ok cut v.p.1) :
      Trim dir cut (addEnd dir (.real v tag) xs) (addEnd dir (.real v tag) xs) 1
  | pop {v : SiteInput S} {tag xs ys k} (remove : ¬dir.ok cut v.p.1) (tail : Trim dir cut xs ys k) :
      Trim dir cut (addEnd dir (.real v tag) xs) ys (k+1)

theorem endpoints (r : Router) (sl : Slice (SiteInput S)) (dir : TrimSide) (ne : 0<sl.size) :
    ∃tag,records r sl=addEnd dir (.real (dir.endpoint sl ne) tag) (records r (dir.shorten sl ne)) := by
  have hi : 0<(records r sl).length := by simpa using ne
  cases dir with
  | low =>
    refine ⟨r.choose (sl.first+0),?_⟩
    simp only [TrimSide.endpoint,TrimSide.shorten,addEnd,sub]
    rw [List.take_of_length_le (by simp),←atIndex r sl 0 ne]
    exact List.drop_zero.symm.trans (List.drop_eq_getElem_cons hi)
  | high =>
    refine ⟨r.choose (sl.first+(sl.size-1)),?_⟩
    simp only [TrimSide.endpoint,TrimSide.shorten,addEnd,sub,List.drop_zero,Nat.sub_zero]
    rw [←atIndex r sl (sl.size-1) (by omega),←List.take_succ_eq_append_getElem (by simp;omega),
      Nat.sub_add_cancel ne,List.take_of_length_le (by simp)]

theorem trim (r : Router) (dir : TrimSide) (cut : ℝ) (sl : Slice (SiteInput S)) :
    Trim dir cut (records r sl) (records r (trimSlice dir cut sl).1) (trimSlice dir cut sl).2 := by
  rw [trimSlice]
  split
  next ne =>
    obtain ⟨tag,eq⟩ := endpoints r sl dir ne
    split
    next keep =>
      dsimp only
      rw [eq]
      exact .keep keep
    next remove =>
      dsimp only
      rw [eq]
      exact .pop remove (trim r dir cut (dir.shorten sl ne))
  next empty =>
    have nil : records r sl=[] := List.length_eq_zero_iff.mp ((length r sl).trans (by omega))
    dsimp only
    rw [nil]
    exact .empty
termination_by sl.size
decreasing_by have := dir.shorten_size sl (by assumption);omega

end Guards

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
