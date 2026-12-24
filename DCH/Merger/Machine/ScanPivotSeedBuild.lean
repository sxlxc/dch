module

public import DCH.Merger.Machine.ScanPivotRaise
import Mathlib.Tactic

/-! A paper-level build from an ordered source pass. Each allocation initializes the leaf, links it at level zero and deposits its locator. Consecutive pairs and terminal triples create the higher levels. The extra high sentinel also covers an empty candidate chain. -/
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

open Build

def Leaf (table : CandidateTable S) (u : Bulk.Address (table.data.size+1)) (k : ℕ) :=
  Bulk.children u=none ∧ u.start=k ∧ u.stop=k+1 ∧
    (separators table.data.size).first u=u ∧ (separators table.data.size).last u=u

theorem leaf_ready {i : ℕ} (h : i≤table.data.size) : Leaf table (atLeaf table i h) i := by
  have lo := at_start h
  have hi : (atLeaf table i h).stop=i+1 := stop_leaf ..
  refine ⟨rfl,lo,hi,?_,?_⟩
  · simp only [separators,lo];rfl
  · simp only [separators,hi,Nat.add_sub_cancel];rfl

inductive Leaves (table : CandidateTable S) (loc : Point → ℕ) :
    List (SiteInput S) → ℕ → Bulk.Address (table.data.size+1) → ℕ → Prop
  | sentinel {u k} (last : Bulk.right u=none) (high : stored table loc u=.high)
      (fields : Leaf table u k) : Leaves table loc [] k u 16
  | step {u v k ticks x xs} (write : stored table loc u=.real x (some (selectedRef (loc x.p))))
      (fields : Leaf table u k) (next : Bulk.right u=some v) (prev : Bulk.left v=some u)
      (more : Leaves table loc xs (k+1) v ticks) :
      Leaves table loc (x::xs) k u (16+ticks)

theorem fill (loc : Point → ℕ) {i : ℕ} (h : i≤table.data.size) :
    Leaves table loc (table.data.toList.drop i) i (atLeaf table i h) (16*(table.data.size-i+1)) := by
  rcases h.lt_or_eq with lt|same
  · have row := fill loc (i:=i+1) lt
    have next := next_leaf lt
    have prev := prev_leaf (table:=table) (i:=i+1) lt (Nat.succ_pos _)
    have part := List.drop_eq_getElem_cons (l:=table.data.toList) (i:=i) (by simpa using lt)
    rw [part,show 16*(table.data.size-i+1)=16+16*(table.data.size-(i+1)+1) by omega]
    refine .step ?_ (leaf_ready h) next prev row
    simp [stored,at_start,lt]
  · subst i
    rw [List.drop_eq_nil_of_le (by simp),Nat.sub_self]
    exact .sentinel (by simp [atLeaf,leaf,SplitterTree.bulkLeaf,Bulk.right,Bulk.count])
      (by simp [stored,at_start]) (leaf_ready _)
termination_by table.data.size-i
decreasing_by omega

def BulkLoad (table : CandidateTable S) (loc : Point → ℕ) (head_ : Bulk.Address (table.data.size+1))
    (work : ℕ) : Prop :=
  ∃m n,Bulk.left head_=none ∧ Leaves table loc table.data.toList 0 head_ m ∧
    Raise head_ n ∧ work=m+n+1

theorem load_index (table : CandidateTable S) (loc : Point → ℕ) :
    ∃work,BulkLoad table loc (atLeaf table 0 (Nat.zero_le _)) work ∧
      work≤42*(table.data.size+1)+1 := by
  have start := fill loc (table:=table) (i:=0) (Nat.zero_le _)
  rw [List.drop_zero] at start
  obtain ⟨n,loaded,price⟩ := Build.raise (n:=table.data.size) (d:=0) (Nat.zero_le _)
  simp [Bulk.count] at price
  exact ⟨_,⟨_,n,by simp [atLeaf,leaf,SplitterTree.bulkLeaf,Bulk.left],start,loaded,rfl⟩,by omega⟩

def Provision (loc : Point → ℕ) (sites : Sites table p q) (work after : ℕ) :=
  ∃u m n,BulkLoad table loc u m ∧ SeedPass table loc sites u u n after ∧ work=m+n

theorem provision {sites : Sites table p q} {n : ℕ}
    (loc : Point → ℕ) (init : SeedQueue table (Exchange.inside sites) n) :
    ∃work after,Provision loc sites work after ∧ Slots table sites.slots after ∧
      work+after≤44*(table.data.size+1)+6000*n+6*sites.records.length := by
  obtain ⟨m,tree,initCost⟩ := load_index table loc
  obtain ⟨k,bank,handles,ready,fee⟩ := startup_pass loc init
  exact ⟨m+k,bank,⟨_,m,k,tree,handles,rfl⟩,ready,by omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
