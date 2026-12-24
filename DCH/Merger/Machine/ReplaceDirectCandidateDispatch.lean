module

public import DCH.Merger.Machine.ReplaceDirectCandidateRoute
import Mathlib.Tactic

/-! Execute the interior replacement by inspecting the return value of
the source decoder. In the contact case that read also supplies the
three marks and clipped predecessor to Apply Shortcuts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open Cslib.Algorithms.Lean ClipAccess

variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {X : Finset Point} {w : Model I d X} {csp : ℕ} {reuse : Point → Option ℕ}
  {t m : Mem} {tag : Option Decode}
local notation "J" => I.replace d p L

theorem Preview.marks {v : Model I d (I.side (!d)).toFinset} {tr : ContactTrace v p L}
    (test : Preview v p lo hi L reuse t m tag)
    (steps : tr.Runs (v.loc p) lo hi reuse)
    (checked : tr.finish.Checked tr.entry.storage (v.loc p) lo hi reuse csp)
    (legal : LegalReplace I d p L) :
    let c := tr.plan.clip.clip.at_
    ∃data,tag=some data ∧ c.left=some data.left ∧ c.center=data.center ∧
      c.right=some data.right ∧ tr.start.finger.before.head?=some data.pred := by
  obtain ⟨same,_,_⟩ := checked.start.gate steps.views.rep legal v.moving.store.edge
  obtain ⟨data,found,a,b,e,pred⟩ := steps.input
  rw [found,steps.views.contacts,(steps.update.init.source.unique test.source).2] at same
  exact ⟨data,Option.some.inj (test.decoded.symm.trans same),a,b,e,pred⟩

/-- The preview is fixed before choosing either implementation. The
proof splits on the returned tag, so the contact case needs no
additional coverage oracle. -/
theorem Preview.dispatch (test : Preview w p lo hi L reuse t m tag)
    (ok : w.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : w.Interior p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.source.A w.source.B).owns I q i)
    (large : 125≤csp) :
    ∃out : CallResult (Model (I.replace d p L) d X),
      Follow w p lo hi L reuse csp tag out ∧
      CandidateRead.Stored w.other out.state.other (cells d w.source.A w.source.B)
        (cells d out.state.source.A out.state.source.B) (headers w.source.l w.source.r d) m lo p hi L ∧
      (w.gate m (w.loc p)).time+(CandidateRead.issue m L).time+96≤out.time ∧
      w.Step (w.loc p) L reuse csp (w.finish (w.loc p) L reuse out) ∧
      Returned w L csp (w.finish (w.loc p) L reuse out) := by
  have absent := absent_pivot ok.legal legal ex gone
  have calls : ∃out,Branch w p L (w.loc p) lo hi reuse csp out := by
    cases tag with
    | none =>
      obtain ⟨out,run,_⟩ := ok.replace_quiet legal absent gp gp' ex ex' inside
        (test.blank.mp rfl) csp policy
      exact ⟨out,.inr run⟩
    | some packet =>
      have hit : w.Contact lo hi := by
        by_contra miss
        cases test.blank.mpr miss
      obtain ⟨out,run,_⟩ := ok.replace_contact legal absent gp gp' ex ex' inside hit large policy
      exact ⟨out,.inl run⟩
  obtain ⟨out,run⟩ := calls
  obtain ⟨route,patch,paid⟩ := run.route test legal
  have pivot := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
  have step : w.Step (w.loc p) L reuse csp (w.finish (w.loc p) L reuse out) :=
    .splice pivot (by simpa only [gone,decide_false] using ok.test legal)
      (Metered.entry_spec _ _ _ _ _).1 run
  exact ⟨out,route,patch,paid,step,(step.correct ok legal gp gp' ex ex').2⟩

/-- End-to-end existence from the source representation, for either
input side. The retained-pivot case is already discharged by
`Model.Valid.keep`. -/
theorem Model.Valid.dispatch (ok : w.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : w.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.source.A w.source.B).owns I q i)
    (large : 125≤csp) :
    ∃(lo hi : Point) (t m : Mem) (tag : Option Decode)
      (out : CallResult (Model (I.replace d p L) d X)),
      Preview w p lo hi L reuse t m tag ∧ Follow w p lo hi L reuse csp tag out ∧
      CandidateRead.Stored w.other out.state.other (cells d w.source.A w.source.B)
        (cells d out.state.source.A out.state.source.B) (headers w.source.l w.source.r d) m lo p hi L ∧
      (w.gate m (w.loc p)).time+(CandidateRead.issue m L).time+96≤out.time ∧
      w.Step (w.loc p) L reuse csp (w.finish (w.loc p) L reuse out) ∧
      Returned w L csp (w.finish (w.loc p) L reuse out) := by
  obtain ⟨lo,hi,range⟩ := inside gone
  obtain ⟨t,m,tag,read⟩ := ok.preview legal (absent_pivot ok.legal legal ex gone) gp ex ex' range policy
  obtain ⟨out,result⟩ := read.dispatch ok legal gone gp gp' ex ex' range policy large
  exact ⟨lo,hi,t,m,tag,out,read,result⟩

end DCH.Merger.Physical.PaperReplace.Direct
