module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Guard
import Mathlib.Tactic

/-! Execution of a directed walk, including the terminal comparison or
terminal pair of edges. The heap is read only. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

def cycle (east : Bool) : Machine :=
  repeatWhileNeq (port 14) (high 15) (port 27) (guard east)

def scan (east : Bool) : Machine :=
  .seq (port 27) (guard east) (cycle east)

def charge (east : Bool) := rate east + 2

def Output (s : State) : Option Exact.Query → Prop
  | none => bankRegs s 6 = .nil
  | some q => At s q

inductive Path (f : Heap) (east : Bool) (g : Gate) :
    Exact.Query → Option Exact.Query → ℕ → Prop
  | empty {q : Exact.Query} (hit : g.stops q) : Path f east g q none 1
  | last {q : Exact.Query} (safe : ¬ g.stops q) (rows : q.ready f)
      (hit : Contact.Visit f east q q false) : Path f east g q (some q) 1
  | step {q p : Exact.Query} {r : Option Exact.Query} {n : ℕ}
      (safe : ¬ g.stops q) (rows : q.ready f)
      (hop : Contact.Visit f east q p true) (tail : Path f east g p r n) :
      Path f east g q r (n+1)

variable {ans : Option Exact.Query} {n : ℕ} {g : Gate}

def Run (east : Bool) (s t : State) (n : ℕ) :=
  (scan east).Runs s t (charge east*n) s.size ∧
  (s.reg (port 14) ≠ s.reg (high 15) → (cycle east).Runs s t (charge east*n + 1) s.size)

private theorem halt (go : (guard east).Runs s t (rate east) s.size) (eq : Signal t false) :
    Run east s t 1 := by
  have done : (cycle east).Runs t t 1 t.size := whileNeq_done (eq.mpr rfl)
  refine ⟨(Routine.seq_runs (port 27) go done).mono (by unfold charge;omega)
    (max_le le_rfl go.output_size),fun ne => ?_⟩
  exact (whileNeq_step ne go done).mono (by unfold charge;omega)
    (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))

theorem Path.runs (path : Path f east g q ans n) (cur : At s q) (eq : gate s = g)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, Run east s t n ∧ t.heap = s.heap ∧ Output t ans ∧ Keeps s t := by
  induction path generalizing s with
  | empty hit =>
    obtain ⟨t,go,hp,out,stop,keep⟩ := exhausted_runs east cur eq hit
    exact ⟨_,halt go stop,hp,out,keep⟩
  | last safe rows hit =>
    obtain ⟨t,go,hp,out,stop,keep⟩ := contact_runs cur eq safe rows sub hit
    exact ⟨_,halt go stop,hp,out,keep⟩
  | step safe rows hop _ ih =>
    obtain ⟨u,go,hp,out,signal,keep⟩ := contact_runs cur eq safe rows sub hop
    obtain ⟨t,⟨_,call⟩,same,fin,preserve⟩ := ih out (keep.gate_eq.trans eq) (by rw [hp];exact sub)
    have tail := call (mt signal.mp (by decide))
    refine ⟨t,⟨?_,fun ne => ?_⟩,same.trans hp,fin,keep.trans preserve⟩
    · exact (Routine.seq_runs (port 27) go tail).mono (by rw [Nat.mul_succ];unfold charge;omega)
        (max_le le_rfl go.output_size)
    exact (whileNeq_step ne go tail).mono (by rw [Nat.mul_succ];unfold charge;omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
