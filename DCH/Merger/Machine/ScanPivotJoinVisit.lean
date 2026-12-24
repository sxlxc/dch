module

public import DCH.Merger.Machine.ScanPivotJoinSplit
public import DCH.Merger.Machine.ScanPivotJoinPosting
import Mathlib.Tactic

/-! Connect the joined cursor to the first query of the existing splitter trace. The log determines the selected or inverted pivot, its child intervals, or the stored suspended response. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open EqualityIndex Publish Exchange
variable {S T U : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {a b : ℕ} {start : Bool} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {table : CandidateTable S}
  {w : EdgeWindows S U} {es : List (PhaseEvent S T G)} {bands : List (StoredBand S T G)}

def Visit (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (cache : Cache) (a b : ℕ)
    (log : RecordedEvents w p q s es) (bands : List (StoredBand S T G)) (n k r : ℕ) : Prop :=
  match log with
  | .stop p q s =>
    (p.point.1=q.point.1 ∧ bands=[] ∧ n=0 ∧ k=0 ∧ r=0) ∨
    ∃(f : PayloadQuery s p q) (z : PayloadPause f), bands=[.normal p q z.saved] ∧ n=f.answer.2 ∧
      Suspended heap loc xs cache a b z k ∧ r=opening z.saved a b false
  | .selected z .. | .inverted z .. => Split heap loc xs cache z k ∧ r=0

def available (s : PayloadState S) (a b : ℕ) (start : Bool) :=
  if start then 64*(b-a) else credit s a b

private theorem positive (f : PayloadQuery s p q) : 0<f.answer.2 := by
  rw [PayloadQuery.answer,clock,OracleArray.State.query]
  split <;> dsimp only <;> omega

private theorem amortized {k n : ℕ} (cost : k≤opening s a b start+44*n+8) (more : 0<n) :
    k≤available s a b start+80*n := by
  unfold available opening at *
  split_ifs at * <;> omega

theorem visit {log : RecordedEvents w p q s es} {n : ℕ}
    (events : log.Output bands n) (win : Window heap loc s.rows xs)
    (ready : Prepared s a b start) :
    ∃k r,Visit heap loc xs (mount xs a b start (numericToken s)) a b log bands n k r ∧
      k+r≤available s a b start+80*n := by
  cases log with
  | stop =>
    rcases events with ⟨eq,rfl,rfl⟩|⟨f,z,_,_,rfl,rfl⟩
    · exact ⟨0,0,.inl ⟨eq,rfl,rfl,rfl,rfl⟩,by omega⟩
    · obtain ⟨k,pause_,fee⟩ := suspend win ready z
      exact ⟨k,_,.inr ⟨f,z,rfl,rfl,pause_,rfl⟩,amortized (by omega) (positive f)⟩
  | @selected _ _ _ _ _ f z _ _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := events
    obtain ⟨k,hit,paid⟩ := fork win ready z
    have := positive f
    exact ⟨k,0,⟨hit,rfl⟩,amortized (by omega) (by omega)⟩
  | @inverted _ _ _ _ _ f z _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := events
    obtain ⟨k,hit,paid⟩ := fork win ready z
    have := positive f
    exact ⟨k,0,⟨hit,rfl⟩,amortized (by omega) (by omega)⟩

variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {route : Router} {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es}
  {rows : SliceRows p.point q.point s.rows} {frame : CandidateFrame table p.point q.point s.rows}
  {inner : AlignedArray (UpperChain S) p.point.1 q.point.1}
  {outer : AlignedArray (UpperChain (discretize T G)) p.point.1 q.point.1}
  {left right : PhaseRef} {out : List SourcePacket} {time : ℕ}

theorem issue_tree (original : treeRun route sta mov log rows frame inner outer left right bands out time)
    (win : Window heap loc s.rows xs) (ready : Prepared s a b start) :
    ∃n k r,log.Output bands n ∧
      Visit heap loc xs (mount xs a b start (numericToken s)) a b log bands n k r ∧
      k+r≤available s a b start+80*time := by
  obtain ⟨n,_,_,_,_,events,_,_,rfl⟩ := original
  obtain ⟨k,r,run,price⟩ := visit events win ready
  exact ⟨n,k,r,events,run,by omega⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
