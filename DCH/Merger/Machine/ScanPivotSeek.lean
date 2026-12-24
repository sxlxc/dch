module

public import DCH.Merger.Machine.ScanPivotSeeded
import Mathlib.Tactic

/-! The construction pass locates splitter endpoints by following leaf links. The two cursors stop on the first vertex not before the left endpoint and the first vertex strictly after the right endpoint, respectively. -/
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
open FingerTree
local notation "Address_" => Bulk.Address (table.data.size+1)
local notation "Base_" => Exact.baseLayout table.data.size
variable {loc : Point → ℕ} {i j : ℕ} {a b : Point}

def passes (incl : Bool) (x y : ℝ) : Prop := if incl then y≤x else y<x

def accept (incl : Bool) (x : ℝ) : Candidate S → Prop
  | .real v _ => passes incl x v.p.1
  | _ => False

inductive Seek (table : CandidateTable S) (loc : Point → ℕ) (incl : Bool) (x : ℝ) :
    Bulk.Address (table.data.size+1) → Bulk.Address (table.data.size+1) → ℕ → Prop
  | stop {u} (done : ¬accept incl x (stored table loc u)) : Seek table loc incl x u u 1
  | step {u v dest k} (take : accept incl x (stored table loc u))
      (next : Bulk.right u=some v) (rest : Seek table loc incl x v dest k) :
      Seek table loc incl x u dest (k+1)

def atLeaf (table : CandidateTable S) (i : ℕ) (h : i≤table.data.size) : Bulk.Address (table.data.size+1) :=
  leaf table.data.size i (Nat.lt_succ_iff.mpr h)

theorem at_start (h : i≤table.data.size) : (atLeaf table i h).start=i := start_leaf ..

theorem next_leaf (h : i<table.data.size) :
    Bulk.right (atLeaf table i h.le)=some (atLeaf table (i+1) h) := by
  simp [atLeaf,leaf,SplitterTree.bulkLeaf,Bulk.right,Bulk.count,h]

theorem prev_leaf (h : i≤table.data.size) (ne : 0< i) :
    Bulk.left (atLeaf table i h)=some (atLeaf table (i-1) (by omega)) := by
  simp [atLeaf,leaf,SplitterTree.bulkLeaf,Bulk.left,ne]

def Passed (table : CandidateTable S) (incl : Bool) (x : ℝ) (i : ℕ) :=
  i≤table.data.size ∧ ∀k (h : k<table.data.size), k< i → passes incl x table.data[k].p.1

def Limit (table : CandidateTable S) (incl : Bool) (x : ℝ) (i : ℕ) :=
  Passed table incl x i ∧ (∀h : i<table.data.size,¬passes incl x table.data[i].p.1)

variable {x y : ℝ} {incl : Bool}

theorem Passed.raise (h : Passed table incl x i) (le : x≤y) : Passed table incl y i := by
  refine ⟨h.1,fun k hi pos => ?_⟩
  have was := h.2 k hi pos
  cases incl
  · exact lt_of_lt_of_le was le
  · exact le_trans was le

theorem seek {i : ℕ} (loc : Point → ℕ) (start : Passed table incl x i) (stop : Limit table incl x j) :
    ∃k, Seek table loc incl x (atLeaf table i start.1) (atLeaf table j stop.1.1) k ∧ k+i=j+1 := by
  rcases lt_trichotomy i j with lt|same|gt
  · have h := lt.trans_le stop.1.1
    have now : Passed table incl x (i+1) :=
      ⟨h,fun a ha le => stop.1.2 a ha (le.trans_le lt)⟩
    obtain ⟨k,walk,len⟩ := seek loc now stop
    refine ⟨_,.step ?_ (next_leaf h) walk,by omega⟩
    simp only [stored,at_start,h,dite_true,accept]
    exact stop.1.2 i h lt
  · subst i
    refine ⟨_,.stop ?_,by omega⟩
    simp only [stored,at_start]
    split
    · exact stop.2 _
    · exact id
  · have h := gt.trans_le start.1
    exact (stop.2 h (start.2 _ h gt)).elim
termination_by j-i
decreasing_by omega

theorem limits (frame : CandidateFrame table a b sl)
    (rows : SliceRows a b sl) (ord : a.1≤b.1) :
    Limit table false a.1 sl.first ∧ Limit table true b.1 sl.past := by
  have bound := sl.bound.trans_eq (congrArg Array.size frame.backing)
  have within (k : ℕ) (h : k<table.data.size) (low : sl.first≤k) (high : k<sl.past) :
      table.data[k].p.1∈Set.Icc a.1 b.1 := by
    let pos := k-sl.first
    have hpos : pos<sl.size := by unfold pos Slice.size;omega
    have mem : sl.get pos hpos∈sl.items := by rw [←sl.atIndex pos hpos]; apply List.getElem_mem
    have same : sl.get pos hpos=table.data[k] := by
      simp [Slice.get,frame.backing,pos,Nat.add_sub_of_le low]
    exact rows.contained _ (same ▸ mem)
  have prior (k : ℕ) (h : k<table.data.size) (lt : k<sl.first) : table.data[k].p.1<a.1 := by
    rw [table.point]
    exact frame.earlier _ _ lt
  have later (k : ℕ) (h : k<table.data.size) (le : sl.past≤k) : b.1<table.data[k].p.1 := by
    rw [table.point]
    exact frame.later _ _ le
  refine ⟨⟨⟨sl.order.trans bound,prior⟩,?_⟩,⟨⟨bound,?_⟩,?_⟩⟩
  · intro h
    rcases lt_or_ge sl.first sl.past with lt|le
    · exact (within _ h le_rfl lt).1.not_gt
    · exact (ord.trans_lt (later _ h le)).not_gt
  · intro k h lt
    rcases lt_or_ge k sl.first with less|le
    · exact (prior k h less).le.trans ord
    · exact (within k h le lt).2
  · intro h
    exact (later _ h le_rfl).not_ge

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
