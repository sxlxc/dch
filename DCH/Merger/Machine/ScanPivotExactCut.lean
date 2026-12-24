module

public import DCH.Merger.Machine.ScanPivotContinuation
import Mathlib.Tactic

/-! The successful deterministic split, including every geometric threshold search, the two replay passes, the final leaf recovery and both fresh children. Additional linear credit pays for inversion trims. -/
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


namespace Exact
open OracleArray.ProbeTree.Replay


def banked (n : ℕ) := reserve n + 1156*n

def credit (x : Task L s) := energy x + 1156*s.rows.size

@[simp] theorem startup (e : Open L sl) : credit e.start=banked sl.size := by
  rw [credit,start_price];rfl

theorem cut (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load s.rows)
    (a : PayloadPivot f) (x : Task L s) (hist : History s) :
    ∃l r work,Cut ports load a x (labels route s (a.rank+1)) l r work ∧
      work+credit l.start+credit r.start≤credit x+7156 := by
  cases x with
  | empty zero => have := a.bound;omega
  | live v z =>
    have hit := reply_split (sl:=s.rows) a.observed
    obtain ⟨leaf,k,solved,height,loc,paid⟩ := pay_split keys z f.change
      (prev:=oracle v s.old) (now:=oracle v f.colors) (fun _ => rfl) (fun _ => rfl)
      hist.history _ hit
    have rank : L.start leaf=s.rows.first+a.rank := by
      change L.start leaf=s.rows.first+(a.rank+1)-1 at loc
      omega
    have read := idx _ height a.rank a.bound rank
    have top := L.leafWidth _ height
    have ord := s.rows.order
    have bound := a.bound
    unfold Slice.size at bound
    have stop : s.rows.past≤L.n := v.bounded
    let vl : Window L a.left :=
      ⟨by change s.rows.first+0<s.rows.first+(a.rank+1);omega,
        by change s.rows.first+(a.rank+1)≤L.n;omega⟩
    let vr : Window L a.right :=
      ⟨by change s.rows.first+(a.rank+1-1)<s.rows.first+s.rows.size;unfold Slice.size;omega,
        by change s.rows.first+s.rows.size≤L.n;unfold Slice.size;omega⟩
    let left : Ends vl.span := ⟨z.ends.first,leaf,z.ends.hfirst,height,z.ends.low,
      by change L.stop leaf=s.rows.first+(a.rank+1);omega⟩
    let right : Ends vr.span := ⟨leaf,z.ends.last,height,z.ends.hlast,rank,
      by change L.stop z.ends.last=s.rows.first+s.rows.size
         have : L.stop z.ends.last=s.rows.past := z.ends.high
         unfold Slice.size;omega⟩
    refine ⟨.live vl left,.live vr right,k,⟨leaf,fun old => (actual keys ports idx v z old f).trans solved,?_,rfl,rfl⟩,?_⟩
    · simpa only [labels,Nat.add_sub_cancel,PayloadPivot.row] using read
    · have lenL : a.left.size=a.rank+1 := by simp [PayloadPivot.left,Slice.left]
      have lenR : a.right.size=s.rows.size+1-(a.rank+1) := by
        simp [PayloadPivot.right,Slice.right]
      change k+reserve (a.rank+1)+reserve (s.rows.size+1-(a.rank+1))≤z.energy+6000 at paid
      rw [startup,startup,lenL,lenR]
      change _≤z.energy+1156*s.rows.size+7156
      unfold banked
      have := a.bound
      omega

theorem trim_credit {dir : TrimSide} {cut : ℝ} (s : Slice (SiteInput S)) :
    let q := trimSlice dir cut s
    q.2+banked q.1.size≤banked s.size+1 := by
  rw [trimSlice]
  split
  next ne =>
    split
    · dsimp only;omega
    · have fee := trim_credit (dir:=dir) (cut:=cut) (dir.shorten s ne)
      have small := dir.shorten_size s ne
      have del := SplitArray.delete_credit ne
      rw [show s.size-1=(dir.shorten s ne).size by omega] at del
      dsimp only [banked,reserve] at fee ⊢
      omega
  next => dsimp only;omega
termination_by s.size
decreasing_by have := dir.shorten_size s (by assumption);omega

end Exact
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
