module

public import DCH.Merger.Machine.ScanPivotSeek
import Mathlib.Tactic

/-! Initialize a site from the two running leaf cursors and one predecessor read. A selected pair executes the linked query to suspension. The charged cursor positions are the handles stored for the next operation. -/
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

variable {arc : Archived table p q} {n : ℕ}

def paired (table : CandidateTable S) (u v : Bulk.Address (table.data.size+1)) :
    Option (Bulk.Address (table.data.size+1) × Bulk.Address (table.data.size+1)) :=
  if u=v then none else (Bulk.left v).map (fun z => (u,z))

theorem pair_fingers {hl : sl.first≤table.data.size} {hh : sl.past≤table.data.size} :
    ∃e : Open Base_ sl,e.tips=paired table (atLeaf table sl.first hl) (atLeaf table sl.past hh) := by
  rcases sl.order.eq_or_lt with same|lt
  · have eq : atLeaf table sl.first hl=atLeaf table sl.past hh := by
      simp [atLeaf,leaf,SplitterTree.bulkLeaf,same]
    exact ⟨.empty (by unfold Slice.size;omega),by rw [paired,ite_eq_left eq];rfl⟩
  · have ne : atLeaf table sl.first hl≠atLeaf table sl.past hh := by
      intro eq
      have := congrArg Bulk.Address.start eq
      rw [at_start,at_start] at this
      exact lt.ne this
    let v : Window Base_ sl := ⟨lt,hh.trans (Nat.le_succ _)⟩
    let tips : Ends v.span :=
      ⟨atLeaf table sl.first hl,atLeaf table (sl.past-1) (by omega),rfl,rfl,at_start _,
        (stop_leaf ..).trans (by change sl.past-1+1=sl.past;omega)⟩
    exact ⟨.live v tips,by rw [paired,ite_eq_right ne,prev_leaf hh (by omega)];rfl⟩

def Begin (loc : Point → ℕ) (arc : Archived table p q) (x : Open Base_ arc.saved.rows)
    (ticks credit : ℕ) : Prop :=
  ((signal p).crossing=true ∨ (signal q).crossing=true) ∧ ticks=0 ∧ credit=0 ∨
    ∃(f : PayloadQuery (.fresh arc.saved.rows) p q) (a : PayloadPause f)
      (y : Task Base_ a.saved),arc.saved=a.saved ∧
      Exact.Stopped (separators _) (stored table loc) a x.start y ticks ∧ credit=deposit y

theorem begin (loc : Point → ℕ) (start : Initial arc n) (e : Open Base_ arc.saved.rows) :
    ∃ticks credit, Begin loc arc e ticks credit ∧
      Receipt table Base_ (p.point,q.point,numericToken arc.saved,signal p,signal q) credit ∧
      ticks+credit≤6000*n := by
  cases start with
  | edge h =>
    exact ⟨0,0,.inl ⟨h,rfl,rfl⟩,.opened e h arc.frame arc.valid.1,le_rfl⟩
  | pause f a eq =>
    let r : Router := ⟨false,(UpperChain S).toArray.map loc,0,0,⟨0,.nil,.nil⟩,⟨0,.nil,.nil⟩⟩
    have idx := stored_resident (loc:=loc) (route:=r) (table:=table) rfl _ arc.frame.backing
    obtain ⟨y,k,run,⟨hist⟩,paid⟩ := stop_price (s:=.fresh arc.saved.rows) (ranked _) (separators _) idx (fresh _) a e.start
    refine ⟨k,_,.inr ⟨f,a,y,eq,run,rfl⟩,?_,?_⟩
    · rw [congrArg numericToken eq]
      exact .saved y hist arc.frame arc.valid.1
    · rwa [Incremental.startup,Nat.zero_add] at paid

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
