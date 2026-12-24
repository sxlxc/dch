module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanTickets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}


variable {job : BandJob} {S T : Finset Point} {H K : Finset Shortcut}
  {e d : EdgeEquality S T H} {x : Data} {sd : Bool} {v l z : State}

theorem Pushed.contains (push : Pushed s t q r job g) : Seed.Contains s.heap t.heap := by
  rw [push.heap]
  exact fun _ _ lk => Divide.include_insert push.fresh _ _ _ (push.keep _ _ lk)

structure Batch (x : Data) (sd : Bool) (h : Heap) (τ : Params)
    (e d : EdgeEquality S T H) (l z s t : State) (events : List Event) : Prop where
  push : ∃ q r job g, Pushed s t q r job g ∧
    ReverseBatch t.heap (saved t (arg 3)) [.reversed (.equality e) (.equality d)]
      g (saved s (arg 3)) (some (e,d,job)) ∧
    Result h false τ (x.lane sd) (x.lane (!sd)) T e l q ∧
    Result h true τ (x.lane sd) (x.lane (!sd)) T d z r
  cursor : t.reg (port 0) = saved s (arg 5)
  frame : Seed.Contains s.heap t.heap
  log : Log t.heap events
  head : saved t (Emit.source 3) = headE events

open Refine
def addBatch : TripleCode := (pushWhole.bank R_tp).bank R_tp

theorem addBatch_runs
    (log : Log s.heap (b::a::events)) (head : saved s (Emit.source 3) = headE (b::a::events))
    (left : Ticket s.heap a false q) (right : Ticket s.heap b true r)
    (one : Result h false τ (x.lane sd) (x.lane (!sd)) T e l q)
    (two : Result h true τ (x.lane sd) (x.lane (!sd)) T d z r) :
    ∃ t, addBatch.Runs (held s l z) (held t l z) 81 (s.size+5) ∧
      SweepAudit addBatch (held s l z) (held t l z) 81 (s.size+5) ∧
      Batch x sd h τ e d l z s t (b::a::events) := by
  have link : b.row 3 = .ptr a.slot := log.links [] _ _ rfl
  obtain ⟨t,job,g,run,_,push⟩ := pushWhole_runs left right head link
  have go := (pushWhole.bank R_tp).bank_runs z.reg (pushWhole.bank_runs l.reg run)
  refine ⟨t,go,sweep_audit go,⟨q,r,job,g,push,push.batch e d,one,two⟩,push.cursor,push.contains,
    log.mono push.contains,?_⟩
  rw [push.bank,Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3),head]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
