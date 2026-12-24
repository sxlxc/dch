module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactRound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

/-- Each nonterminal comparison consumes exactly one directed edge. -/
inductive Walk (f : Heap) (east : Bool) : Exact.Query → Exact.Query → ℕ → Prop
  | last {q : Exact.Query} (rows : q.ready f) (halt : Visit f east q q false) : Walk f east q q 1
  | step {q p r : Exact.Query} {n : ℕ} (rows : q.ready f) (advance : Visit f east q p true)
      (more : Walk f east p r n) : Walk f east q r (n+1)

def loop (east : Bool) : Machine := FingerTree24Mut.repeatWhileNeq (port 14) (high 15) (port 27) (round east)
def scan (east : Bool) : Machine := .seq (port 27) (round east) (loop east)
def charge (east : Bool) := rate east + 2

variable {r : Exact.Query} {n : ℕ}

theorem Walk.runs (walk : Walk f east q r n) (cur : At s q)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (scan east).Runs s t (charge east*n) s.size ∧ t.heap = s.heap ∧
      At t r ∧ Signal t false ∧
      (s.reg (port 14) ≠ s.reg (high 15) → (loop east).Runs s t (charge east*n+1) s.size) := by
  induction walk generalizing s with
  | last rows halt =>
    obtain ⟨t,go,hp,out,eq⟩ := round_runs cur rows sub halt
    have done : (loop east).Runs t t 1 t.size := FingerTree24Mut.whileNeq_done (eq.mpr rfl)
    refine ⟨_,(Routine.seq_runs (port 27) go done).mono (by unfold charge;omega)
      (max_le le_rfl go.output_size),hp,out,eq,fun ne => ?_⟩
    exact (FingerTree24Mut.whileNeq_step ne go done).mono (by unfold charge;omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))
  | @step q p r n rows step _ ih =>
    obtain ⟨u,go,hp,out,eq⟩ := round_runs cur rows sub step
    obtain ⟨t,_,same,fin,flag,rest⟩ := ih out (by rw [hp];exact sub)
    have tail := rest (mt eq.mp (by decide))
    rw [Nat.mul_succ]
    refine ⟨_,(Routine.seq_runs (port 27) go tail).mono (by unfold charge;omega)
      (max_le le_rfl go.output_size),same.trans hp,fin,flag,fun ne => ?_⟩
    exact (FingerTree24Mut.whileNeq_step ne go tail).mono (by unfold charge;omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))

theorem scan_runs (walk : Walk f east q r n) (cur : At s q)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (scan east).Runs s t (charge east*n) s.size ∧
      Hardware.Audited (scan east) s t (charge east*n) s.size ∧
      t.heap = s.heap ∧ At t r ∧ Signal t false := by
  obtain ⟨t,go,hp,out,flag,_⟩ := walk.runs cur sub
  exact ⟨_,go,Hardware.audited go,hp,out,flag⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
