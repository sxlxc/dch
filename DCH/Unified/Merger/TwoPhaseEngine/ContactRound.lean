module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactAdvance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

def shift (east pick : Bool) : Machine := .seq (port 27) (test east (some pick))
  (ifEq (port 14) (high 15) (.skip _ _) (advance east pick))

def round (east : Bool) : Machine := .seq (port 27) (test east none)
  (ifEq (port 14) (high 15) (shift east false) (shift east true))

def rate (east : Bool) :=
  fee east none + max (fee east (some false)) (fee east (some true)) + 16

inductive Visit (f : Heap) (east : Bool) (q : Exact.Query) : Exact.Query → Bool → Prop
  | stop (hit : bit east q (some (bit east q none)) = false) : Visit f east q q false
  | step {a} (pick : Bool) (choice : bit east q none = pick)
      (above : bit east q (some pick) = true)
      (hop : Link pick f east (if pick then q.b else q.d) a) :
      Visit f east q (next q pick a) true

theorem At.keep (cur : At s q) (bank : bankRegs t = bankRegs s) : At t q :=
  ⟨Exact.Query.keep cur.1 bank,(congrFun bank _).trans cur.2⟩

def Signal (s : State) (more : Bool) :=
  s.reg (port 14) = s.reg (high 15) ↔ more = false

variable {r : Exact.Query} {more : Bool}

theorem shift_runs (cur : At s q) (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap)
    (visit : Visit f east q r more) :
    let p := bit east q none
    ∃ t, (shift east p).Runs s t (fee east (some p)+12) s.size ∧
      t.heap = s.heap ∧ At t r ∧ Signal t more := by
  intro p
  obtain ⟨u,go,hp,bank,res⟩ := test_runs east (some p) cur ready sub
  have cu := cur.keep bank
  cases visit with
  | stop hit =>
    have eq := res.mpr hit
    have run := ifEq_true (Q:=advance east p) eq (Routine.skip_runs u)
    exact ⟨u,(Routine.seq_runs (port 27) go run).mono (by omega)
      (max_le le_rfl (max_le go.output_size go.output_size)),hp,cu,iff_of_true eq rfl⟩
  | step pick choice above hop =>
    subst pick
    have ne := mt res.mp (Bool.not_eq_false _ |>.mpr above)
    obtain ⟨t,call,same,bit_,out⟩ := advance_runs cu (by rw [hp];exact sub) hop
    have run := ifEq_false (P:=.skip _ _) ne call
    refine ⟨t,(Routine.seq_runs (port 27) go run).mono (by omega)
      (max_le le_rfl (max_le go.output_size go.output_size)),same.trans hp,out,?_⟩
    have zero : t.reg (high 15) = u.reg (high 15) := out.2.trans cu.2.symm
    simp [Signal,bit_,zero,ne]

theorem round_runs (cur : At s q) (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap)
    (visit : Visit f east q r more) :
    ∃ t, (round east).Runs s t (rate east) s.size ∧
      t.heap = s.heap ∧ At t r ∧ Signal t more := by
  obtain ⟨u,go,hp,bank,res⟩ := test_runs east none cur ready sub
  obtain ⟨t,call,same,out,sg⟩ := shift_runs (cur.keep bank) ready (by rw [hp];exact sub) visit
  refine ⟨t,?_,same.trans hp,out,sg⟩
  cases e : bit east q none
  · rw [e] at call
    have run := ifEq_true (Q:=shift east true) (res.mpr e) call
    exact (Routine.seq_runs (port 27) go run).mono (by unfold rate;omega)
      (max_le le_rfl (max_le go.output_size go.output_size))
  rw [e] at call
  have run := ifEq_false (P:=shift east false) (mt res.mp (by simp [e])) call
  exact (Routine.seq_runs (port 27) go run).mono (by unfold rate;omega)
    (max_le le_rfl (max_le go.output_size go.output_size))

end DCH.Unified.Merger.TwoPhaseEngine.Contact
