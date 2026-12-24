module

public import DCH.Merger.Machine.ScanPivotPaidCell
import Mathlib.Tactic

/-! Execute every forward and reverse dispatch against the archived slot sequence. The consumed balance is the sum of the previously stored deposits. The output slots retain exactly the balance paid by the traversal. -/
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

local notation "Old" => SiteEnd S V G

def DispatchRun (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S) {p q : Old}
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels) (mov : EdgeTape D EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (arr : ColumnArray D) (c : Historical.Cell table p q) (l r : Option PhaseRef)
    (bs : List (SiteBand S T G)) (ps : List SourcePacket) (work : ℕ) (kept : List SearchSlot)
    (before after : ℕ) : Prop :=
  match p,q,c with
  | _,_,.forward _ _ arc .. =>
    ∃a b,∃x : Handle L arc.cell,stocked (L:=L) arc.cell x before ∧
      ForwardRun ports load route sta mov base valid table arr arc.cell x a b l r bs ps work kept after
  | _,_,.reverse .. => ps=[.reverse l r] ∧ work=8 ∧ kept=[] ∧ before=0 ∧ after=0

inductive PassRun (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (table : CandidateTable S) : {p q : Old} → Sites table p q → ColumnArray D →
      Option PhaseRef → List StationSeed → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → ℕ → ℕ → Prop
  | done (p : Old) (arr : ColumnArray D) (left : Option PhaseRef) :
      PassRun ports load route sta mov base valid table (.done p) arr left [] left [] [] 1 [] 0 0
  | step {p q r : Old} {c : Historical.Cell table p q} {s : Sites table q r}
      {mid : Option PhaseRef} (arr : ColumnArray D) (seed : StationSeed) (origin : seed.origin=q.point)
      (pick : route.reuse sta mov arr seed=some mid)
      (head : DispatchRun ports load route sta mov base valid (arr.align q.point.1).1 c left mid headBands packets₁ m first i j)
      (tail : PassRun ports load route sta mov base valid table s (arr.align q.point.1).2.1 mid inputs last
        tailBands back n lastSlots k z) :
      PassRun ports load route sta mov base valid table (.step c s) arr left (seed::inputs) last
        (headBands++tailBands) (packets₁++back) ((arr.align q.point.1).2.2.2+m+n+37) (first++lastSlots) (i+k) (j+z)

variable {src dst : SiteEnd S V G} {seeds : List StationSeed}
  {c : Historical.Cell table src dst} {sites : Sites table src dst}
  {l r : Option PhaseRef} {bs : List (SiteBand S T G)} {ps : List SourcePacket} {time : ℕ}
  {kept : List SearchSlot} {arr : ColumnArray (UpperChain (discretize T G))}
  {ports : ProbeTree.Interval.Ports L} {work after before : ℕ}

theorem DispatchRun.book
    (run : DispatchRun ports load route sta mov base validBase arr c l r bs ps work kept before after) :
    Book table L kept after := by
  cases c with
  | forward =>
    obtain ⟨_,_,_,_,start⟩ := run
    exact start.book
  | reverse =>
    obtain ⟨_,_,rfl,_,rfl⟩ := run
    exact .nil

theorem PassRun.book
    (run : PassRun ports load route sta mov base validBase table sites arr l seeds r bs ps work kept before after) :
    Book table L kept after := by
  induction run with
  | done => exact .nil
  | step _ _ _ _ head _ ih => exact head.book.append ih

theorem recover {p q : Old} {i : ℕ} (arc : Archived table p q)
    (held : Receipt table L (p.point,q.point,numericToken arc.saved,signal p,signal q) i) :
    ∃x : Handle L arc.cell,stocked (L:=L) arc.cell x i := by
  rcases held.take arc.frame arc.valid.1 arc.valid.2.1.1.le with ⟨x,hist,rfl⟩|⟨⟨tips⟩,edge,rfl⟩
  · exact ⟨reuse arc x,stocked_reuse arc x hist⟩
  · cases p <;> cases q <;> first | exact ⟨tips,True.intro⟩ | simp [signal] at edge

theorem dispatch_cell (call : Pivot.dispatch route sta mov base validBase arr c l r bs ps time kept)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (store : Resident table route L load) (cached : Book table L (c.save []) before) :
    ∃work after,DispatchRun ports load route sta mov base validBase arr c l r bs ps work kept before after ∧
      work+after≤before+6000*time := by
  cases c with
  | forward p q arc sound width =>
    obtain ⟨a,b,run⟩ := call
    cases cached with
    | cons item tail =>
      cases tail
      obtain ⟨x,hist⟩ := recover arc item
      obtain ⟨k,n,go,fee⟩ := forward run keys ports store arc.cell_framed x hist
      exact ⟨_,_,⟨a,b,x,hist,go⟩,fee⟩
  | reverse =>
    obtain ⟨rfl,rfl,rfl⟩ := call
    cases cached
    exact ⟨8,0,⟨rfl,rfl,rfl,rfl,rfl⟩,by omega⟩

theorem split_step {p q r : Old} {c : Historical.Cell table p q} {rest : Sites table q r}
    (cached : Book table L (Sites.step c rest).slots before) :
    ∃i j,Book table L (c.save []) i ∧ Book table L rest.slots j ∧ before=i+j := by
  rw [Sites.slots,show c.save rest.slots=c.save []++rest.slots by cases c <;> rfl] at cached
  exact cached.split

theorem traversal
    (run : Traversal route sta mov base validBase table sites arr l seeds r bs ps time kept)
    (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (store : Resident table route L load) (cached : Book table L sites.slots before) :
    ∃work after,PassRun ports load route sta mov base validBase table sites arr l seeds r bs ps work kept before after ∧
      work+after≤before+6000*time := by
  induction run generalizing before with
  | done p arr left =>
    cases cached
    exact ⟨_,_,.done p arr left,by omega⟩
  | step arr seed origin pick head _ ih =>
    obtain ⟨i,j,front,back,rfl⟩ := split_step cached
    obtain ⟨k,_,start,fee⟩ := dispatch_cell head keys ports store front
    obtain ⟨n,_,next,more⟩ := ih back
    exact ⟨_,_,.step arr seed origin pick start next,by omega⟩

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
