module

public import DCH.Merger.Machine.ScanPivotJoinPermit
import Mathlib.Tactic

/-! Execute the retained-site query, including the endpoint retraction case. A successful split returns the actual source row, both new window fingers and the public locator from field two. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open ProbeTree ProbeTree.Replay ProtectedSearch TreeSplitter CandidateWindow

variable {S T V : Finset Point} {K G : Finset Shortcut}
  {p q : SiteEnd S T G} {tab : CandidateTable S} {st : PayloadState S} {a b : ℕ}
  {heap : Storage} {loc : Point → ℕ} {xs : List ℕ}
  {red blue : Option Point} {col : ProtectedColoring st.rows.size}
  {hm : st.old.Shrinks col} {bits : st.rows.Realizes (fun q => q.test red blue) col}
  {start : Bool} {i : ℕ} {f : PayloadQuery st p q}

theorem clock (hm : st.old.Shrinks col) (bits : st.rows.Realizes (fun q => q.test red blue) col) :
    (st.rows.query st.state hm _ bits).2 =
      ((st.state.shrink hm).query (st.rows.oracle _ col bits)).rounds := by
  unfold Slice.query
  dsimp only
  split <;> rfl

theorem pause (win : Window heap loc st.rows xs) (h : Prepared st a b start) (z : PayloadPause f) :
    ∃k,Steps heap xs st p.redExit q.blueExit a b start
      (.pause (atPos z.later) (tips (row xs) (atPos z.later))) k ∧
      Carried z.saved a b ∧ k+credit z.saved a b ≤ opening st a b start+44*f.answer.2 := by
  obtain ⟨k,run,good,fee⟩ := work win h f.change f.bits
  have obs := reply_pause (sl:=st.rows) z.observed
  rw [obs] at run good fee
  rw [PayloadQuery.answer,clock]
  exact ⟨k,run,⟨h.carried.1.shrinks f.change,good⟩,fee⟩

theorem opening_split (win : Window heap loc st.rows xs) (h : Prepared st a b start)
    {bound : i<st.rows.size} {free : col.Uncolored (i+1)}
    (call : (st.rows.query st.state hm _ bits).1=.cut (i+1) free) :
    ∃k u,Steps heap xs st red blue a b start (.found (.cell u)) k ∧
      decode heap u=some (view (st.rows.get i bound)) ∧
      FingerTree.Code.read heap u 2=some (.ptr (loc (st.rows.get i bound).p)) ∧
      k≤opening st a b start+44*(st.rows.query st.state hm _ bits).2 := by
  obtain ⟨k,run,_,fee⟩ := work win h hm bits
  have obs := reply_split (sl:=st.rows) call
  obtain ⟨u,same,key,name⟩ := win.read bound
  rw [obs,ProbeTree.Junction.observed,same] at run
  rw [obs,charged,Nat.add_zero] at fee
  rw [clock]
  exact ⟨k,u,run,key,name,fee⟩

theorem pivot (win : Window heap loc st.rows xs) (h : Prepared st a b start) (z : PayloadPivot f) :
    ∃k u,Steps heap xs st p.redExit q.blueExit a b start (.found (.cell u)) k ∧
      decode heap u=some (view z.row) ∧ FingerTree.Code.read heap u 2=some (.ptr (loc z.row.p)) ∧
      k≤opening st a b start+44*f.answer.2 :=
  opening_split win h (bound:=z.bound) z.observed

end DCH.Merger.Physical.PaperReplace.Direct.Junction
