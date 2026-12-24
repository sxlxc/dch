module

public import DCH.Merger.Machine.ReplaceDirectCandidateFrame
public import DCH.Merger.Machine.ReplaceDirectStep
import Mathlib.Tactic

/-! The contact and quiet cases charge the same measured candidate
update. The routine reads the registers of the admitted source run,
and writes the packet in the actual successor table. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open Cslib.Algorithms.Lean

variable {I U : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {X : Finset Point} {w : Model I d X} {handle csp : ℕ} {reuse : Point → Option ℕ}
local notation "J" => I.replace d p L

theorem CandidateRead.Stored.time {V T : Finset Point} {old : CandidateTable V}
    {next : CandidateTable T} {before after_ : List Cell} {root : ℕ} {m : Mem}
    (s : Stored old next before after_ root m lo p hi L) :
    (issue m L).time=22*L.length+56 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cost,_⟩ := s
  exact cost

def CandidateRead.Delivered (w : Model I d X) (handle : ℕ) (lo p hi : Point)
    (L : List Point) (reuse : Point → Option ℕ) (out : CallResult (Model U d X)) : Prop :=
  ∃t m,
    SourceRun w.source.heap d handle L reuse t m ∧
    Stored w.other out.state.other (cells d w.source.A w.source.B)
      (cells d out.state.source.A out.state.source.B) (headers w.source.l w.source.r d) m lo p hi L ∧
    (issue m L).time≤out.time

theorem Branch.candidates {out : CallResult (Model (I.replace d p L) d X)}
    (run : Branch w p L handle lo hi reuse csp out) :
    CandidateRead.Delivered w handle lo p hi L reuse out := by
  rcases run with hit|miss
  · cases hit with
    | run tr steps phase cuts =>
      have issued := phase.start.candidate_rows steps.views.rep
      refine ⟨_,_,steps.update.init.source,?_,?_⟩
      · change CandidateRead.Stored _ _ _ (cells d tr.finish.image.A tr.finish.image.B) _ _ _ _ _ _
        rw [tr.finish.cells]
        exact issued
      · change _ ≤ tr.work lo hi
        rw [issued.time]
        unfold ContactTrace.work Outcome.work Plan.prepareCost
        omega
  · cases miss with
    | run q steps source frame =>
      have issued := source.candidate_rows steps.views.rep
      refine ⟨_,_,steps.splice,?_,?_⟩
      · change CandidateRead.Stored _ _ _ (cells d q.image.A q.image.B) _ _ _ _ _ _
        rw [steps.cells]
        exact issued
      · change _ ≤ q.time
        rw [issued.time]
        unfold QuietTrace.time Cabinet.blankExtra
        omega

theorem Model.Step.candidates {out : CallResult (Model U d X)}
    (step : w.Step (w.loc p) L reuse csp out) (ok : w.Valid)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    ∃lo hi,CandidateRead.Delivered w (w.loc p) lo p hi L reuse out := by
  cases step with
  | keep same =>
    rw [ok.test legal] at same
    exact absurd (of_decide_eq_true same) gone
  | @splice q l r after_ pivot _ _ run =>
    have found := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    obtain ⟨t,m,src,issued,bill⟩ := run.candidates
    exact ⟨l,r,t,m,src,issued,bill.trans (Nat.le_add_right ..)⟩

/-- A non-retaining replacement has a measured local candidate read in
the very execution that satisfies the report, locator and cost bounds. -/
theorem Model.Valid.with_candidates (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : w.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.source.A w.source.B).owns I q i)
    (large : 125≤csp) (gone : p∉L) :
    ∃out : CallResult (Model (I.replace d p L) d X),
      w.Step (w.loc p) L reuse csp out ∧ Returned w L csp out ∧
      ∃lo hi,CandidateRead.Delivered w (w.loc p) lo p hi L reuse out := by
  obtain ⟨out,step⟩ := ok.total legal gp gp' ex ex' inside policy large
  exact ⟨out,step,(step.correct ok legal gp gp' ex ex').2,step.candidates ok legal gone⟩

end DCH.Merger.Physical.PaperReplace.Direct
