module

public import DCH.Merger.Machine.ScanPivotChoice
import Mathlib.Tactic

/-! Trimming a shared interval takes one neighbor link per discarded row. Both height-zero pointers stay on the same underlying level. -/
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


def Pop (dir : TrimSide) (t : FingerTree.Links ι ℕ) (before after : Option (ι × ι)) :=
  match before with
  | none => False
  | some (a,b) =>
    if t.low a=t.high b then after=none else
      match dir with
      | .low => ∃v,t.next a=some v ∧ after=some (v,b)
      | .high => ∃v,t.prev b=some v ∧ after=some (a,v)

theorem pop (keys : Ranked L) (dir : TrimSide) (x : Open L sl) (ne : 0<sl.size) :
    ∃y : Open L (dir.shorten sl ne),Pop dir t x.tips y.tips := by
  cases x with
  | empty zero => omega
  | live v e =>
    have lo : L.start e.first=sl.first := e.low
    have hi : L.stop e.last=sl.past := e.high
    have first := L.leafWidth _ e.hfirst
    have last := L.leafWidth _ e.hlast
    have low := keys.low e.first
    have high := keys.high e.last
    have shrink := dir.shorten_size sl ne
    have len : sl.size=sl.past-sl.first := rfl
    have := v.bounded
    by_cases same : t.low e.first=t.high e.last
    · exact ⟨.empty (by omega),by simp [Open.tips,Pop,same]⟩
    have many : 1<sl.size := by omega
    cases dir with
    | low =>
      cases eq : t.next e.first with
      | none => have := L.next_none _ eq;omega
      | some next =>
        obtain ⟨level,rank⟩ := L.next_some _ _ eq
        let child : Window L (TrimSide.low.shorten sl ne) :=
          ⟨by change sl.first+1<sl.first+sl.size;omega,by change sl.first+sl.size≤L.n;omega⟩
        let ends : Ends child.span := ⟨next,e.last,level.trans e.hfirst,e.hlast,
          by change L.start next=sl.first+1;omega,
          by change L.stop e.last=sl.first+sl.size;omega⟩
        exact ⟨.live child ends,by rw [Open.tips,Pop,ite_eq_right same];exact ⟨next,eq,rfl⟩⟩
    | high =>
      cases eq : t.prev e.last with
      | none => have := L.prev_none _ eq;omega
      | some prev =>
        obtain ⟨level,rank⟩ := L.prev_some _ _ eq
        let child : Window L (TrimSide.high.shorten sl ne) :=
          ⟨by change sl.first+0<sl.first+(sl.size-1);omega,
            by change sl.first+(sl.size-1)≤L.n;omega⟩
        let ends : Ends child.span := ⟨e.first,prev,e.hfirst,level.trans e.hlast,
          lo,by change L.stop prev=sl.first+(sl.size-1);omega⟩
        exact ⟨.live child ends,by rw [Open.tips,Pop,ite_eq_right same];exact ⟨prev,eq,rfl⟩⟩

theorem end_read (idx : Indexed route L load sl) (dir : TrimSide) (x : Open L sl)
    (ne : 0<sl.size) :
    ∃a b tag,x.tips=some (a,b) ∧
      load (match dir with | .low => a | .high => b)=.real (dir.endpoint sl ne) tag := by
  cases x with
  | empty zero => omega
  | live v e =>
    cases dir with
    | low =>
      refine ⟨e.first,e.last,route.choose (sl.first+0),rfl,?_⟩
      exact idx _ e.hfirst 0 ne e.low
    | high =>
      refine ⟨e.first,e.last,route.choose (sl.first+(sl.size-1)),rfl,?_⟩
      apply idx _ e.hlast (sl.size-1) (by omega)
      have hi : L.stop e.last=sl.past := e.high
      have := L.leafWidth _ e.hlast
      unfold Slice.size at *
      omega

end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
