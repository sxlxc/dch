module

public import DCH.Merger.Machine.ScanPivotJoinCharged
import Mathlib.Tactic

/-! Extract all active joined queries from the station traversal in order. Reversals consume no forward splitter. Costs add over the matching live slots, independently of the sizes of the untouched wings. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Schedule
open EqualityIndex Publish
open Cslib.Algorithms.Lean
variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Old" => SiteEnd S V G
local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
  {heap : Storage} {loc : Point → ℕ} {layout_ : List ℕ}
  {arr : ColumnArray (UpperChain (discretize T G))}


open EqualityIndex.Pivot
def CheckedCell (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) {p q : Old} (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (arr : ColumnArray D) (c : Historical.Cell table p q) (l r : Option PhaseRef)
    (bs : List (SiteBand S T G)) (ps : List SourcePacket) (time : ℕ) (kept : List SearchSlot)
    (marks : List Mark) (k u : ℕ) : Prop :=
  match p,q,c with
  | _,_,.forward _ _ rec_ .. =>
    ∃a b i,marks=[i] ∧ Charged heap loc layout_ route sta mov base valid table arr rec_.cell a b l r bs ps time kept i k u
  | _,_,.reverse .. => ps=[.reverse l r] ∧ time=8 ∧ kept=[] ∧ marks=[] ∧ k=0 ∧ u=0

inductive Pass (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ) (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (table : CandidateTable S) : {p q : Old} → Sites table p q → ColumnArray D →
      Option PhaseRef → List StationSeed → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → List Mark → ℕ → ℕ → Prop
  | done (p : Old) (arr : ColumnArray D) (left : Option PhaseRef) :
      Pass heap loc layout_ route sta mov base valid table (.done p) arr left [] left [] [] 1 [] [] 0 0
  | step {p q r : Old} {c : Historical.Cell table p q} {s : Sites table q r}
      {mid : Option PhaseRef} (arr : ColumnArray D) (seed : StationSeed) (origin : seed.origin=q.point)
      (pick : route.reuse sta mov arr seed=some mid)
      (head : CheckedCell heap loc layout_ route sta mov base valid (arr.align q.point.1).1 c left mid headBands pkt m front_ cells_ k u)
      (tail : Pass heap loc layout_ route sta mov base valid table s (arr.align q.point.1).2.1 mid inputs last
        tailBands back n lastSlots tail_ j z) :
      Pass heap loc layout_ route sta mov base valid table (.step c s) arr left (seed::inputs) last
        (headBands++tailBands) (pkt++back) ((arr.align q.point.1).2.2.2+m+n+37) (front_++lastSlots)
          (cells_++tail_) (k+j) (u+z)


variable {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket}
  {time before after work : ℕ} {kept : List SearchSlot} {i : Mark} {marks : List Mark}

variable {p q : SiteEnd S V G} {c : Historical.Cell table p q}
  {sites : Sites table p q} {seeds : List StationSeed}

theorem checkedCell (run : Pivot.dispatch route sta mov base validBase arr c l r bs ps time kept)
    (src : Memory heap loc table layout_) (ok : Marked (c.save []) marks before) :
    ∃k u,CheckedCell heap loc layout_ route sta mov base validBase arr c l r bs ps time kept marks k u ∧
      k+u≤before+80*time := by
  cases c with
  | forward p q arc _ _ =>
    obtain ⟨a,b,h⟩ := run
    cases ok with
    | cons seen done_ =>
      cases done_
      obtain ⟨k,u,charged,fee⟩ := forward h src arc.cell_framed (assigned arc seen)
      exact ⟨k,u,⟨a,b,_,rfl,charged⟩,fee⟩
  | reverse =>
    obtain ⟨rfl,rfl,rfl⟩ := run
    cases ok
    exact ⟨0,0,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by omega⟩

private theorem split_step {u : SiteEnd S V G} {tail : Sites table q u}
    (ok : Marked (Sites.step c tail).slots marks before) :
    ∃l r i j,Marked (c.save []) l i ∧ Marked tail.slots r j ∧ marks=l++r ∧ before=i+j := by
  rw [Sites.slots,show c.save tail.slots=c.save []++tail.slots by cases c <;> rfl] at ok
  exact separate ok

theorem pass (run : Pivot.Traversal route sta mov base validBase table sites arr l seeds r bs ps time kept)
    (src : Memory heap loc table layout_) (ok : Marked sites.slots marks before) :
    ∃k u,Pass heap loc layout_ route sta mov base validBase table sites arr l seeds r bs ps time kept marks k u ∧
      k+u≤before+80*time := by
  induction run generalizing before marks with
  | done p arr left =>
    cases ok
    exact ⟨0,0,.done p arr left,by omega⟩
  | step arr seed origin pick head _ ih =>
    obtain ⟨_,_,_,_,front,back,rfl,rfl⟩ := split_step ok
    obtain ⟨_,_,run,paid⟩ := checkedCell head src front
    obtain ⟨_,_,remaining,cost⟩ := ih back
    exact ⟨_,_,.step arr seed origin pick run remaining,by omega⟩

theorem CheckedCell.project
    (step : CheckedCell heap loc layout_ route sta mov base validBase arr c l r bs ps time kept marks work after) :
    Pivot.dispatch route sta mov base validBase arr c l r bs ps time kept := by
  cases c with
  | forward =>
    obtain ⟨a,b,_,_,call⟩ := step
    exact ⟨a,b,call.project⟩
  | reverse =>
    obtain ⟨_,_,h,_⟩ := step
    exact ⟨by assumption,by assumption,h⟩

theorem Pass.project
    (steps : Pass heap loc layout_ route sta mov base validBase table sites arr l seeds r bs ps time kept marks work after) :
    Pivot.Traversal route sta mov base validBase table sites arr l seeds r bs ps time kept := by
  induction steps with
  | done p arr left => exact .done p arr left
  | step arr seed origin pick head _ ih => exact .step arr seed origin pick head.project ih

end Schedule

end DCH.Merger.Physical.PaperReplace.Direct.Junction
