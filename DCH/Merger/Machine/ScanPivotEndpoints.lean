module

public import DCH.Merger.Machine.ScanPivotShared
import Mathlib.Tactic

/-! Represent a fresh interval by two actual leaf pointers. A suspended interval retains its live search position. Empty intervals use no fingers. -/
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


inductive Open (L : FingerTree.Layout t) (sl : Slice (SiteInput S)) where
  | empty (zero : sl.size=0)
  | live (v : Window L sl) (e : Ends v.span)

inductive Task (L : FingerTree.Layout t) (s : PayloadState S) where
  | empty (zero : s.rows.size=0)
  | live (v : Window L s.rows) (z : Closed v.span s.old)

def Open.tips : Open L sl → Option (ι × ι)
  | .empty _ => none
  | .live _ e => some (e.first,e.last)

def Open.start : Open L sl → Task L (.fresh sl)
  | .empty z => .empty z
  | .live v e => .live v (close e)

def Task.credit : Task L s → ℕ
  | .empty _ => bank 0
  | .live _ z => z.credit

@[simp] theorem Open.price (e : Open L sl) : e.start.credit=bank sl.size := by
  cases e with
  | empty z => exact congrArg bank z.symm
  | live _ _ => rfl

theorem from_ends {w : Span L} (e : Ends w) (lo : w.base=sl.first) (hi : w.past=sl.past) :
    ∃u : Open L sl,u.tips=some (e.first,e.last) := by
  let v : Window L sl := ⟨lo ▸ hi ▸ w.proper,hi ▸ w.bounded⟩
  let b : Ends v.span := ⟨e.first,e.last,e.hfirst,e.hlast,e.low.trans lo,e.high.trans hi⟩
  exact ⟨.live v b,rfl⟩

def Stopped (keys : Ranked L) (a : PayloadPause f) (x : Task L s) (y : Task L a.saved)
    (work : ℕ) : Prop :=
  match x with
  | .empty zero => y=.empty zero ∧ work=1
  | .live v z =>
    ∃next cov,ask keys z f.change=(.pause next cov,work) ∧ y=.live v next

theorem stop (keys : Ranked L) (a : PayloadPause f) (x : Task L s) :
    ∃y work,Stopped keys a x y work ∧ work+y.credit≤x.credit+32 := by
  cases x with
  | empty zero => exact ⟨.empty zero,1,⟨rfl,rfl⟩,by simp [Task.credit];omega⟩
  | live v z =>
    have fee := paid keys z f.change
    dsimp only at fee
    cases e : ask keys z f.change with
    | mk out k =>
      rw [e] at fee
      cases out with
      | pause next cov => exact ⟨_,k,⟨next,cov,e,rfl⟩,fee⟩
      | split hit _ => exact (a.covered _ (Span.within hit).2.2).elim

def Cut (keys : Ranked L) (load : ι → Candidate S) (a : PayloadPivot f) (x : Task L s)
    (tag : Option PhaseRef) (l : Open L a.left) (r : Open L a.right) (work : ℕ) : Prop :=
  match x with
  | .empty _ => False
  | .live v z =>
    ∃i,∃hit : (v.span.pad f.colors).Uncolored i,∃b,
      ask keys z f.change=(.split hit b,work) ∧
      load b.pivot=.real a.row tag ∧
      l.tips=some (b.left.ends.first,b.left.ends.last) ∧
      r.tips=some (b.right.ends.first,b.right.ends.last)

end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
