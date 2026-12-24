module

public import DCH.Merger.Machine.ReplaceDirectCandidateGate
import Mathlib.Tactic

/-! A measured branch test for interior Replace. The pilot read is
independent of any plan. Every admitted branch is on the same source
state, so the decoder and the candidate writer each run once. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open Cslib.Algorithms.Lean ClipAccess

variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {X : Finset Point} {w : Model I d X} {csp : ℕ} {reuse : Point → Option ℕ}
  {out : CallResult (Model (I.replace d p L) d X)} {t m : Mem} {tag : Option Decode}
local notation "J" => I.replace d p L

def Model.gate (w : Model I d X) (m : Mem) (handle : ℕ) :=
  CandidateRead.gate m d handle w.moving.ports w.moving.store.edge

structure Preview (w : Model I d X) (p lo hi : Point) (L : List Point) (reuse : Point → Option ℕ)
    (t m : Mem) (tag : Option Decode) : Prop where
  source : SourceRun w.source.heap d (w.loc p) L reuse t m
  decoded : (w.gate m (w.loc p)).ret=some tag
  cost : (w.gate m (w.loc p)).time≤656
  blank : tag=none ↔ ¬w.Contact lo hi

theorem Model.Valid.preview (ok : w.Valid) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (ex : exclusive I) (ex' : exclusive (J))
    (inside : w.Interior p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.source.A w.source.B).owns I q i) :
    ∃t m tag,Preview w p lo hi L reuse t m tag := by
  have fixed := ok.fixedSet
  subst X
  obtain ⟨view,rep⟩ := ok.interpret gp ex
  obtain ⟨x,step⟩ := rep.rep.enter legal gone ex ex' gp ⟨inside.1,inside.2⟩ policy
  obtain ⟨same,cost,empty⟩ := step.gate rep.rep legal w.moving.store.edge
  rw [rep.contacts] at same cost empty
  rw [same,Option.some.injEq] at empty
  refine ⟨_,_,_,step.reads.source,same,?_,empty⟩
  exact cost.trans_le (Nat.add_le_add_right (decode_cost ..) _)

def Follow (w : Model I d X) (p lo hi : Point) (L : List Point) (reuse : Point → Option ℕ)
    (csp : ℕ) (tag : Option Decode) (out : CallResult (Model (I.replace d p L) d X)) : Prop :=
  match tag with
  | none => QuietCall I d p L (w.loc p) lo hi reuse csp w out
  | some _ => ContactCall I d p L (w.loc p) lo hi reuse csp w out

/-- The three shell fetches and branch checks use 32 of the 128
constant steps charged by either result constructor. The original
decoder and the candidate update occupy disjoint summands. -/
theorem Branch.route (run : Branch w p L (w.loc p) lo hi reuse csp out)
    (test : Preview w p lo hi L reuse t m tag) (legal : LegalReplace I d p L) :
    Follow w p lo hi L reuse csp tag out ∧
    CandidateRead.Stored w.other out.state.other (cells d w.source.A w.source.B)
      (cells d out.state.source.A out.state.source.B) (headers w.source.l w.source.r d) m lo p hi L ∧
    (w.gate m (w.loc p)).time+(CandidateRead.issue m L).time+96≤out.time := by
  obtain ⟨_,_,source,rows,_⟩ := run.candidates
  rw [((source.unique test.source).2)] at rows
  refine ⟨?_,rows,?_⟩
  · have returned := test.decoded
    unfold Model.gate at returned
    rcases run with hit|miss
    · cases hit with
      | @run w tr steps phase cuts =>
        obtain ⟨same,_,_⟩ := phase.start.gate steps.views.rep legal w.moving.store.edge
        obtain ⟨data,found,_⟩ := steps.input
        rw [found,steps.views.contacts,(steps.update.init.source.unique test.source).2] at same
        rw [Option.some.inj (returned.symm.trans same)]
        exact ContactCall.run tr steps phase cuts
    · cases miss with
      | @run w q steps source frame =>
        obtain ⟨same,_,_⟩ := source.gate steps.views.rep legal w.moving.store.edge
        rw [steps.views.contacts,steps.empty,(steps.splice.unique test.source).2] at same
        rw [Option.some.inj (returned.symm.trans same)]
        exact QuietCall.run q steps source frame
  · rw [rows.time]
    unfold Model.gate Model.loc
    rcases run with hit|miss
    · cases hit with
      | @run w tr steps phase cuts =>
        obtain ⟨_,cost,_⟩ := phase.start.gate steps.views.rep legal w.moving.store.edge
        rw [←(steps.update.init.source.unique test.source).2,←steps.views.contacts,cost]
        change _ ≤ tr.work lo hi
        unfold ContactTrace.work ContactTrace.localTime Outcome.work Plan.prepareCost
        omega
    · cases miss with
      | @run w q steps source frame =>
        obtain ⟨_,cost,_⟩ := source.gate steps.views.rep legal w.moving.store.edge
        rw [steps.views.contacts] at cost
        rw [←(steps.splice.unique test.source).2,cost]
        change _ ≤ q.time
        unfold QuietTrace.time Cabinet.blankExtra
        omega

end DCH.Merger.Physical.PaperReplace.Direct
