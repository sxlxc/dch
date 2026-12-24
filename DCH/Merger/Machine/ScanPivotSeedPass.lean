module

public import DCH.Merger.Machine.ScanPivotSeedCell
import Mathlib.Tactic

/-! Initialize all forward handles by two monotone level-zero walks of the same tree. At most two visits per candidate beyond a constant per site suffice for locating all endpoints. All linked pauses and their saved credit are charged to the initial query trace. -/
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

inductive SeedPass (table : CandidateTable S) (loc : Point → ℕ) :
    {p q : SiteEnd S T G} → Sites table p q →
      Bulk.Address (table.data.size+1) → Bulk.Address (table.data.size+1) → ℕ → ℕ → Prop
  | done {u v} (p : SiteEnd S T G) : SeedPass table loc (.done p) u v 1 0
  | skip {e f width sign u v k n} {z : SiteEnd S T G} {tail : Sites table (.equality f) z}
      (rest : SeedPass table loc tail u v k n) :
      SeedPass table loc (.step (.reverse e f width sign) tail) u v (k+1) n
  | store {p q r : SiteEnd S T G} {arc : Archived table p q}
      {sound width u v x y c d k n m h} {tail : Sites table q r}
      (low : Seek table loc false p.point.1 u x c)
      (high : Seek table loc true q.point.1 v y d)
      {tips : Open (baseLayout table.data.size) arc.saved.rows}
      (pair : tips.tips=paired table x y) (pause : Begin loc arc tips k n)
      (rest : SeedPass table loc tail x y m h) :
      SeedPass table loc (.step (.forward p q arc sound width) tail) u v (c+d+k+4+m) (n+h)

variable {sites : Sites table p q} {n : ℕ}

theorem boot (loc : Point → ℕ) (init : SeedQueue table (Exchange.inside sites) n)
    (u : Passed table false p.point.1 i) (v : Passed table true p.point.1 j) :
    ∃work after,SeedPass table loc sites (atLeaf table i u.1) (atLeaf table j v.1) work after ∧
      Slots table sites.slots after ∧
      work+after+i+j≤2*table.data.size+6000*n+6*sites.records.length+1 := by
  induction sites generalizing i j n with
  | done p =>
    have := u.1
    have := v.1
    exact ⟨_,_,.done p,.nil,by omega⟩
  | step c tail ih =>
    have width := c.width
    rw [Sites.records,List.length_cons]
    cases c with
    | reverse =>
      obtain ⟨_,_,rest,book,fee⟩ := ih init (u.raise width.le) (v.raise width.le)
      exact ⟨_,_,.skip rest,book,by omega⟩
    | forward p q arc sound lt =>
      cases init with
      | cons first more =>
        obtain ⟨low,high⟩ := limits arc.frame arc.valid.1 lt.le
        obtain ⟨_,l,iCost⟩ := seek loc u low
        obtain ⟨_,h,jCost⟩ := seek loc (v.raise lt.le) high
        obtain ⟨tips,pair⟩ := pair_fingers (table:=table) (sl:=arc.saved.rows) (hl:=low.1.1) (hh:=high.1.1)
        obtain ⟨_,_,seed,head_,spent⟩ := begin loc first tips
        obtain ⟨_,_,rest,book,fee⟩ := ih more (low.1.raise lt.le) high.1
        exact ⟨_,_,.store l h pair seed rest,.cons head_ book,by omega⟩

theorem startup_pass (loc : Point → ℕ) (init : SeedQueue table (Exchange.inside sites) n) :
    ∃work after,SeedPass table loc sites (atLeaf table 0 (Nat.zero_le _))
        (atLeaf table 0 (Nat.zero_le _)) work after ∧
      Slots table sites.slots after ∧
      work+after≤2*table.data.size+6000*n+6*sites.records.length+1 := by
  exact boot loc init (i:=0) (j:=0) ⟨Nat.zero_le _,by intros;omega⟩ ⟨Nat.zero_le _,by intros;omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
