module

public import DCH.Merger.Machine.ScanPivotMount
import Mathlib.Tactic

/-! Specifications for a tagged, doubly linked candidate sequence. The two subintervals have the same tags as the parent, including the retained cut row. Reading either end is a finger read. -/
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

def records (r : Router) (sl : Slice (SiteInput S)) :=
  input sl (labels r (.fresh sl))

@[simp] theorem length (r : Router) (sl : Slice (SiteInput S)) :
    (records r sl).length=sl.size := segment_length ..

theorem slot {α : Type} (row : ℕ → α) (lo m i : ℕ)
    (hi : i < (segment row lo m).length) :
    (segment row lo m)[i]=row (lo+i) := by
  induction m generalizing i lo with
  | zero => simp [ProbeTree.segment] at hi
  | succ m ih =>
    cases i with
    | zero => simp [ProbeTree.segment]
    | succ i =>
      simp only [ProbeTree.segment,List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

theorem atIndex (r : Router) (sl : Slice (SiteInput S)) (i : ℕ) (hi : i<sl.size) :
    (records r sl)[i]'(by simpa using hi)=.real (sl.get i hi) (r.choose (sl.first+i)) := by
  unfold records input
  erw [slot,Nat.add_comm]
  simp [tagged,labels,PayloadState.fresh,hi]

theorem sub (r : Router) (sl : Slice (SiteInput S)) (a b : ℕ) (h : a ≤ b) (hb : b ≤ sl.size) :
    records r (sl.sub a b h hb)=((records r sl).drop a).take (b-a) := by
  apply List.ext_getElem
  · simp;omega
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop]
    rw [atIndex r (sl.sub a b h hb) i (by simpa using hi),
      atIndex r sl (a+i) (by simp at hi;omega)]
    simp [Slice.sub,Slice.get,Nat.add_assoc]

theorem tips (r : Router) (sl : Slice (SiteInput S)) :
    (records r sl).head?.getD .high=firstTip r sl ∧
    (records r sl).getLast?.getD .low=lastTip r sl := by
  by_cases h : 0<sl.size
  · have ne : records r sl≠[] := List.length_pos_iff.mp (by simpa using h)
    rw [List.head?_eq_some_head ne,List.getLast?_eq_some_getLast ne,
      List.head_eq_getElem,List.getLast_eq_getElem]
    simp only [length,Option.getD_some]
    rw [atIndex r sl 0 h,atIndex r sl _ (by omega)]
    simp [firstTip,lastTip,tagged,labels,PayloadState.fresh,h.ne']
  · have z : sl.size=0 := by omega
    have empty : records r sl=[] := List.length_eq_zero_iff.mp ((length r sl).trans z)
    simp only [empty,(emptyTips r z).1,(emptyTips r z).2]
    exact ⟨rfl,rfl⟩

variable {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}

theorem children (r : Router) (a : PayloadPivot f) :
    records r a.left=(records r s.rows).take (a.rank+1) ∧
    records r a.right=(records r s.rows).drop a.rank := by
  simp [PayloadPivot.left,PayloadPivot.right,Slice.left,Slice.right,sub]

end Guards

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
