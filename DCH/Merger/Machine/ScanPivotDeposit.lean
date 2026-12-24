module

public import DCH.Merger.Machine.ScanPivotBacking
public import DCH.Splitter.ProbeEscrow
import Mathlib.Tactic

/-! The linked position gets a supplementary credit only for recorded moves. It has zero cost at fresh sites, even immediately after a trim, split or mutation. -/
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

def deposit : Task L s → ℕ
  | .empty _ => 0
  | .live _ z => HeldCredit z s.state

@[simp] theorem startup (e : Open L sl) : deposit e.start=0 := by cases e <;> rfl

theorem cap (x : Task L s) : deposit x ≤ 6000*s.state.moves := by
  cases x with
  | empty _ => exact Nat.zero_le _
  | live _ _ => exact Nat.sub_le ..

theorem clock (s : PayloadState S) {c : ProtectedColoring s.rows.size}
    (hm : s.old.Shrinks c) (test : SiteInput S → Bool × Bool) (bits : s.rows.Realizes test c) :
    (s.rows.query s.state hm test bits).2=((s.state.shrink hm).query (s.rows.oracle test c bits)).rounds := by
  unfold Slice.query
  dsimp only
  split <;> rfl

theorem stop_price (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (idx : Indexed route L load s.rows) (h : History s) (a : PayloadPause f) (x : Task L s) :
    ∃y work,Exact.Stopped ports load a x y work ∧ Nonempty (History a.saved) ∧
      work+deposit y≤deposit x+6000*f.answer.2 := by
  have hist : History a.saved := h.update a.observed
  cases x with
  | empty zero =>
    refine ⟨.empty zero,1,⟨rfl,rfl⟩,⟨hist⟩,?_⟩
    change 1+0≤0+6000*f.answer.2
    rw [PayloadQuery.answer,clock,State.query]
    split <;> dsimp only <;> omega
  | live v z =>
    obtain ⟨next,k,run,fee⟩ :=
      pause_progress z f.change (oracle v s.old) (oracle v f.colors) h.history _
        (reply_pause (sl:=s.rows) a.observed)
    refine ⟨_,k,⟨next,fun old => (actual keys ports idx v z old f).trans run,rfl⟩,⟨hist⟩,?_⟩
    rw [PayloadQuery.answer,clock]
    exact fee

def SplitAt (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    {c : ProtectedColoring s.rows.size} (hm : s.old.Shrinks c)
    (test : SiteInput S → Bool × Bool) (x : Task L s)
    {i : ℕ} (bound : i < s.rows.size) (tag : Option PhaseRef)
    (l : Open L (s.rows.left (i+1) bound)) (r : Open L (s.rows.right (i+1) bound))
    (work : ℕ) : Prop :=
  match x with
  | .empty _ => False
  | .live _ z =>
    ∃pivot,(∀h : History s,physical ports z hm (access load h.test) (access load test)=(.split pivot,work)) ∧
      load pivot=.real (s.rows.get i bound) tag ∧
      l.tips=some (z.ends.first,pivot) ∧ r.tips=some (pivot,z.ends.last)

theorem split_price (keys : Ranked L) (ports : ProbeTree.Interval.Ports L)
    (idx : Indexed route L load s.rows) (x : Task L s) (hist : History s)
    {c : ProtectedColoring s.rows.size} (hm : s.old.Shrinks c)
    (test : SiteInput S → Bool × Bool) (bits : s.rows.Realizes test c)
    {i : ℕ} (bound : i < s.rows.size) {free : c.Uncolored (i+1)}
    (obs : (s.rows.query s.state hm test bits).1=.cut (i+1) free) :
    ∃l r work,SplitAt ports load hm test x bound (route.choose (s.rows.first+i)) l r work ∧
      work≤deposit x+6000*(s.rows.query s.state hm test bits).2 := by
  cases x with
  | empty zero => omega
  | live v z =>
    have hit := reply_split (sl:=s.rows) obs
    obtain ⟨leaf,k,solved,height,loc,paid⟩ := split_progress keys z hm
      (prev:=oracle v s.old) (now:=oracle v c) (fun _ => rfl) (fun _ => rfl)
      hist.history _ hit
    have rank : L.start leaf=s.rows.first+i := by
      change L.start leaf=s.rows.first+(i+1)-1 at loc
      omega
    have read := idx _ height i bound rank
    have top := L.leafWidth _ height
    have ord := s.rows.order
    have stop : s.rows.past≤L.n := v.bounded
    let vl : Window L (s.rows.left (i+1) bound) :=
      ⟨by change s.rows.first+0<s.rows.first+(i+1);omega,
        by change s.rows.first+(i+1)≤L.n;unfold Slice.size at bound;omega⟩
    let vr : Window L (s.rows.right (i+1) bound) :=
      ⟨by change s.rows.first+(i+1-1)<s.rows.first+s.rows.size;omega,
        by change s.rows.first+s.rows.size≤L.n;unfold Slice.size;omega⟩
    let left : Ends vl.span := ⟨z.ends.first,leaf,z.ends.hfirst,height,z.ends.low,
      by change L.stop leaf=s.rows.first+(i+1);omega⟩
    let right : Ends vr.span := ⟨leaf,z.ends.last,height,z.ends.hlast,rank,
      by change L.stop z.ends.last=s.rows.first+s.rows.size
         have : L.stop z.ends.last=s.rows.past := z.ends.high
         unfold Slice.size;omega⟩
    refine ⟨.live vl left,.live vr right,k,⟨leaf,?_,read,rfl,rfl⟩,?_⟩
    · intro old
      exact (physical_eq keys ports z hm
        (fun x level l r => reads v idx old.test s.old old.realizes x level ⟨l,r⟩)
        (fun x level l r => reads v idx _ c bits x level ⟨l,r⟩)).trans solved
    · rw [clock]
      exact paid

theorem cut_price (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load s.rows)
    (a : PayloadPivot f) (x : Task L s) (hist : History s) :
    ∃l r work,Exact.Cut ports load a x (labels route s (a.rank+1)) l r work ∧
      work≤deposit x+6000*f.answer.2 := by
  obtain ⟨l,r,k,run,fee⟩ := split_price keys ports idx x hist f.change _ f.bits a.bound a.observed
  refine ⟨l,r,k,?_,fee⟩
  simp only [labels,Nat.add_sub_cancel]
  cases x <;> exact run

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
