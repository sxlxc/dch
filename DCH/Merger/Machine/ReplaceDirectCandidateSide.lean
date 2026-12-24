module

public import DCH.Merger.Machine.ReplaceDirectCandidateDispatch
public import DCH.Merger.Machine.ReplaceDirectExecuteSide
import Mathlib.Tactic

/-! Both input sides use the same gate. This projection recovers that
gate from an arbitrary admitted execution, including the source heap
and the exact successor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open Cslib.Algorithms.Lean ClipAccess

variable {I U : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {X : Finset Point} {v : Model I d X} {csp : ℕ} {reuse : Point → Option ℕ}
  {out : CallResult (Model (I.replace d p L) d X)} {w : Active I}
local notation "J" => I.replace d p L

theorem Branch.preview (run : Branch v p L (v.loc p) lo hi reuse csp out)
    (legal : LegalReplace I d p L) :
    ∃t m tag,Preview v p lo hi L reuse t m tag := by
  rcases run with hit|miss
  · cases hit with
    | @run a tr steps phase cuts =>
      obtain ⟨same,cost,empty⟩ := phase.start.gate steps.views.rep legal a.moving.store.edge
      rw [steps.views.contacts] at same cost empty
      rw [same,Option.some.injEq] at empty
      exact ⟨_,_,_,steps.update.init.source,same,
        cost.trans_le (Nat.add_le_add_right (decode_cost ..) _),empty⟩
  · cases miss with
    | @run a q steps source frame =>
      obtain ⟨same,cost,empty⟩ := source.gate steps.views.rep legal a.moving.store.edge
      rw [steps.views.contacts] at same cost empty
      rw [same,Option.some.injEq] at empty
      exact ⟨_,_,_,steps.splice,same,cost.trans_le (Nat.add_le_add_right (decode_cost ..) _),empty⟩

inductive CandidateRead.Path (v : Model I d X) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) : {U : Inputs} → CallResult (Model U d X) → Prop where
  | run {lo hi : Point} {t m : Mem} {tag : Option Decode}
      {out : CallResult (Model (I.replace d p L) d X)}
      (input : Preview v p lo hi L reuse t m tag)
      (branch : Follow v p lo hi L reuse csp tag out)
      (written : CandidateRead.Stored v.other out.state.other (cells d v.source.A v.source.B)
        (cells d out.state.source.A out.state.source.B) (headers v.source.l v.source.r d) m lo p hi L)
      (cost : (v.gate m (v.loc p)).time+(CandidateRead.issue m L).time+96≤out.time) :
      CandidateRead.Path v p L reuse csp (v.finish (v.loc p) L reuse out)

theorem Model.Step.decoded {result : CallResult (Model U d X)}
    (step : v.Step (v.loc p) L reuse csp result) (ok : v.Valid)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    CandidateRead.Path v p L reuse csp result := by
  cases step with
  | keep same =>
    rw [ok.test legal] at same
    exact absurd (of_decide_eq_true same) gone
  | @splice q l r after_ pivot _ _ run =>
    have found := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    obtain ⟨_,_,_,test⟩ := run.preview legal
    obtain ⟨route,patch,cost⟩ := run.route test legal
    exact .run test route patch cost

def CandidateRead.Selected (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (ans : CallResult (Active U)) : Prop :=
  ∃(X : Finset Point) (v : Model I d X) (elapsed : ℕ) (result : CallResult (Model U d X)),
    Select w d v elapsed ∧ v.source=w.source ∧ v.loc=w.loc ∧
    v.Step (v.loc p) L reuse csp result ∧ CandidateRead.Path v p L reuse csp result ∧
    ans=combine w elapsed result

theorem Replace.decoded {ans : CallResult (Active U)}
    (run : Replace w d (w.loc p) L reuse csp ans) (ok : w.Valid)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    CandidateRead.Selected w d p L reuse csp ans := by
  cases run with
  | run select step =>
    obtain ⟨valid,source,loc,_,_⟩ := select.correct ok
    rw [←loc] at step
    exact ⟨_,_,_,_,select,source,loc,step,step.decoded valid legal gone,rfl⟩

theorem Active.Valid.dispatch (ok : w.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : Startup.Inside I d p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.source.A w.source.B).owns I q i)
    (large : 125≤csp) :
    ∃ans : CallResult (Active (J)),Replace w d (w.loc p) L reuse csp ans ∧
      CandidateRead.Selected w d p L reuse csp ans ∧ Complete w L csp ans := by
  obtain ⟨X,v,k,select⟩ := ok.select d
  obtain ⟨valid,source,loc,_,_⟩ := select.correct ok
  rw [←source] at policy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step,_⟩ :=
    valid.dispatch legal gone gp gp' ex ex' (valid.in_range inside) policy large
  rw [loc] at step
  have run := Replace.run select step
  exact ⟨_,run,run.decoded ok legal gone,(run.correct ok legal gp gp' ex ex').2⟩

end DCH.Merger.Physical.PaperReplace.Direct
