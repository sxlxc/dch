module

public import DCH.Merger.Machine.ScanPivotSeedPass
import Mathlib.Tactic

/-! Bottom-up index construction. A parent gets the outer leaf fingers and separator keys of its first and last children. The child list and return links are the very fields used by the search. -/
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
open FingerTree FingerTree.Bulk
namespace Build
variable {n d i : ℕ}
local notation "A" => Address (n+1)

def node (d : ℕ) (hd : d≤(n+1).log2) (i : ℕ) (hi : i<count (n+1) d) : A :=
  ⟨d,hd,⟨i,hi⟩⟩

variable {hd : d≤(n+1).log2} {hi : i<count (n+1) d}

theorem linked (h : i+1<count (n+1) d) :
    right (node d hd i hi)=some (node d hd (i+1) h) ∧
      left (node d hd (i+1) h)=some (node d hd i hi) := by
  simp [node,right,left,h]

theorem end_row (h : i+1=count (n+1) d) :
    right (node d hd i hi)=none := by simp [node,right,h]

theorem first_row (h : 0<count (n+1) d) :
    left (node d hd 0 h)=none := by simp [node,left]

def Family (root : A) (cs : Children A) :=
  Bulk.children root=some cs ∧
    (∀x∈cs.list,parent x=root) ∧
    (cs.list.map (separators n).first).head?=some ((separators n).first root) ∧
    (cs.list.map (separators n).last).getLast?=some ((separators n).last root) ∧
    (cs.list.map Address.start).head?=some root.start ∧
    (cs.list.map Address.stop).getLast?=some root.stop

theorem inherit_ports {root : A} {cs : Children A}
    (child : Bulk.children root=some cs) (up : ∀x∈cs.list,parent x=root) :
    Family root cs := by
  obtain ⟨_,lo,hi,_⟩ := child_spec root child
  refine ⟨child,up,?_,?_,lo,hi⟩
  · cases cs <;> simp only [Children.list,List.map_cons,List.head?_cons,Option.some.injEq] at lo ⊢ <;>
      simp [separators,lo]
  · cases cs <;> simp [Children.list] at hi ⊢ <;> simp [separators,hi]

variable {ha : d+1≤(n+1).log2} {hb : i<count (n+1) (d+1)}

theorem points_back {j : ℕ} {hj : j<count (n+1) d}
    (lo : 2*i≤j) (hi : j<2*i+2 ∨ i+1=count (n+1) (d+1)) :
    parent (node d (by omega) j hj)=node (d+1) ha i hb := by
  have h : d<(n+1).log2 := ha
  have eq : min (j/2) (count (n+1) (d+1)-1)=i := by omega
  simp [node,parent,h,eq]

theorem pair {hx : 2*i<count (n+1) d} {hy : 2*i+1<count (n+1) d}
    (no : ¬(i+1=count (n+1) (d+1) ∧ 2*i+2<count (n+1) d)) :
    Family (node (d+1) ha i hb)
      (.two (node d (by omega) (2*i) hx) (node d (by omega) (2*i+1) hy)) := by
  apply inherit_ports
  · simp [node,Bulk.children,no,Bulk.child]
  · intro x h
    simp only [Children.list,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> apply points_back <;> omega

theorem triple {hx : 2*i<count (n+1) d} {hy : 2*i+1<count (n+1) d}
    {hz : 2*i+2<count (n+1) d} (last : i+1=count (n+1) (d+1)) :
    Family (node (d+1) ha i hb)
      (.three (node d (by omega) (2*i) hx) (node d (by omega) (2*i+1) hy)
        (node d (by omega) (2*i+2) hz)) := by
  apply inherit_ports
  · simp [node,Bulk.children,last,hz,Bulk.child]
  · intro x h
    simp only [Children.list,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> apply points_back <;> omega

end Build
end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
