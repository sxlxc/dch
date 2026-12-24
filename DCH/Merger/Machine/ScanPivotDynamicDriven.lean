module

public import DCH.Merger.Machine.ScanPivotDynamicContact
import Mathlib.Tactic

/-! Every legal Model.Step issues its own edited-root dispatch from the selected layout. A quiet step and a same-point packet make no special joined query. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open EqualityIndex Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}

inductive Actions (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (book : List Ordinary.Descriptor) (before : ℕ) :
    {X : Finset Point} → Model I d X → {U : Inputs} → CallResult (Model U d X) → ℕ → ℕ → Prop
  | keep {X : Finset Point} (w : Model I d X) (same : (w.test (w.loc p) L).ret=true) :
    Actions I d p L reuse csp book before w (w.keep (w.loc p) L) 0 before
  | quiet {lo hi : Point} {v : Model I d (I.side (!d)).toFinset}
      (q : QuietTrace v p L lo hi) (steps : q.Runs (v.loc p) reuse)
      (source : Open q.start (v.loc p) lo hi reuse)
      (bridge : QuietFrame q.start q.image q.call csp) :
    Actions I d p L reuse csp book before v (v.finish (v.loc p) L reuse q.result) 0 before
  | contact {lo hi : Point} {v : Model I d (I.side (!d)).toFinset}
      (t : ContactTrace v p L) (steps : t.Runs (v.loc p) lo hi reuse)
      (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
      (cuts : Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
        t.entry.guide.contacts v.fixed.ports)
      {k u} (paid : Applied t lo hi reuse book before k u) :
    Actions I d p L reuse csp book before v (v.finish (v.loc p) L reuse (t.result lo hi)) k u

variable {U : Inputs} {ans : CallResult (Model U d X)}

theorem drive (step : w.Step (w.loc p) L reuse csp ans)
    (prior : w.Valid) (legal : LegalReplace I d p L) (after : ans.state.Valid)
    (rear : Ordinary.Rear w book before) :
    ∃k u,Actions I d p L reuse csp book before w ans k u ∧
      k+u≤before+160*L.length+106+20068*ans.time := by
  cases step with
  | keep same => exact ⟨_,_,.keep _ same,by omega⟩
  | @splice q left right out pivot diff entry call =>
    have found := (prior.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    have gone : p∉L := by
      have eq := prior.test legal
      rw [diff] at eq
      exact of_decide_eq_false eq.symm
    rcases call with hit|miss
    · cases hit with
      | run t steps phase cuts =>
        obtain ⟨k,u,run,price⟩ :=
          contact prior legal gone
            (.splice pivot diff entry (.inl (.run t steps phase cuts))) after steps phase rear
        refine ⟨_,_,.contact t steps phase cuts run,?_⟩
        have rev : t.scans.reverse≤(t.result left right).time := by
          change _≤t.work left right
          unfold ContactTrace.work Outcome.work
          omega
        rw [Model.finish]
        dsimp only
        omega
    · cases miss with
      | run q steps source bridge =>
        exact ⟨_,_,.quiet q steps source bridge,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
