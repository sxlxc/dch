module

public import DCH.Merger.Machine.ScanPivotEndpoints
import Mathlib.Tactic

/-! Allow the actual level-linked search to pick any valid row. Replay a recorded pivot whenever the decisions agree. With at most one selectable point this needs no extra hypothesis about the search. -/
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


def Forced (f : PayloadQuery s p q) :=
  ∀i j,f.colors.Uncolored i → f.colors.Uncolored j → i=j

def Agrees (a : PayloadPivot f) (x : Task L s) : Prop :=
  match x with
  | .empty _ => True
  | .live v z =>
    ∀i,∀hit : (v.span.pad f.colors).Uncolored i, (run (z.position.shrink (Span.pad_changes f.change))).reply=.found i hit →
      i-v.span.base=a.rank+1

theorem forced (a : PayloadPivot f) (x : Task L s) (only : Forced f) : Agrees a x := by
  cases x with
  | empty _ => trivial
  | live v z =>
    intro i hit _
    exact only _ _ (Span.within hit).2.2 a.free

theorem cut (keys : Ranked L) (idx : Indexed route L load s.rows)
    (a : PayloadPivot f) (x : Task L s) (same : Agrees a x) :
    ∃l r work,Cut keys load a x (labels route s (a.rank+1)) l r work ∧
      work+l.start.credit+r.start.credit≤x.credit+32 := by
  cases x with
  | empty zero => have := a.bound;omega
  | live v z =>
    let scan := run (z.position.shrink (Span.pad_changes f.change))
    cases e : scan.reply with
    | pause next cov => exact (cov _ ((v.span.offset f.colors _).mpr a.free)).elim
    | found i hit =>
      have eq : i-v.span.base=a.rank+1 := same i hit e
      have abs : i=s.rows.first+(a.rank+1) := by
        change i-s.rows.first=a.rank+1 at eq
        omega
      let b := branch keys z.ends hit
      have off := s.rows.order
      have first : (Span.left hit).base=a.left.first := rfl
      have last : (Span.left hit).past=a.left.past := abs
      have first' : (Span.right hit).base=a.right.first := by
        change i-1=s.rows.first+(a.rank+1-1)
        omega
      have last' : (Span.right hit).past=a.right.past := by
        change s.rows.past=s.rows.first+(s.rows.past-s.rows.first)
        omega
      obtain ⟨left,hl⟩ := from_ends b.left.ends first last
      obtain ⟨right,hr⟩ := from_ends b.right.ends first' last'
      have solve : ask keys z f.change=(.split hit b,scan.rounds+b.visits) := by
        unfold OracleArray.ProbeTree.Interval.query
        dsimp only
        rw [show run (z.position.shrink (Span.pad_changes f.change))=scan from rfl,e]
      have rank : L.start b.pivot=s.rows.first+a.rank := by rw [b.ordinal];omega
      have read := idx _ b.level a.rank a.bound rank
      refine ⟨left,right,_,⟨i,hit,b,solve,?_,hl,hr⟩,?_⟩
      · simpa only [labels,Nat.add_sub_cancel,PayloadPivot.row] using read
      · have fee := paid keys z f.change
        dsimp only at fee
        rw [solve] at fee
        change scan.rounds+b.visits+((close _).credit+(close _).credit)≤z.credit+32 at fee
        have lsize : (Span.left hit).size=a.left.size := congrArg₂ (·-·) last first
        have rsize : (Span.right hit).size=a.right.size := congrArg₂ (·-·) last' first'
        rw [close_credit,close_credit,lsize,rsize] at fee
        rw [Open.price,Open.price,Task.credit]
        omega

end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
