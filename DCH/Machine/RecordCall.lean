module

public import DCH.Machine.RecordStep
import Mathlib.Tactic

/-! A whole run with widened fields has the same labels, clock and peak.
Every record that's live throughout retains all of its appended fields. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.RecordFields
open PointerMachine.HeapFrame FingerTree.Code.Flow
open scoped Classical
variable {M : PointerMachine}
set_option backward.isDefEq.respectTransparency false

def history (e : Extra K) : List M.State → List (machine M K).State
  | [] => []
  | s::ss => state e s :: history (stepExtra s e) ss

def finish (e : Extra K) : List M.State → Extra K
  | [] => e
  | s::ss => finish (stepExtra s e) ss

theorem execution (e : Extra K) {s t : M.State} {ops ss} (run : M.transitions.Execution s ops t ss)
    (halt : M.code t.pc=.halt) :
    (machine M K).transitions.Execution (state e s) ops (state (finish e ss) t) (history e ss) := by
  induction run generalizing e with
  | refl t => simpa [history,finish,stepExtra,halt] using Cslib.LTS.Execution.refl (lts:=(machine M K).transitions) (state e t)
  | stepL st tail ih => exact .stepL ⟨st.1,step e st.2⟩ (ih _ halt)

theorem finish_live (e : Extra K) {xs : List M.State} {a : ℕ} (live : ∀s∈xs,a∈s.heap.keys) : finish e xs a=e a := by
  induction xs generalizing e with
  | nil => rfl
  | cons s ss ih => exact (ih _ (fun z hz => live z (.tail _ hz))).trans (keep e (live _ List.mem_cons_self))

def call (e : Extra K) {s t : M.State} (run : M.Call s t) : (machine M K).Call (state e s) (state (finish e run.states) t) :=
  ⟨run.instructions,history e run.states,execution e run.exec run.halted,by simp [machine,state,run.halted,fields]⟩

@[simp] theorem call_time (e : Extra K) {s t : M.State} (run : M.Call s t) : (call e run).time=run.time := rfl

private theorem histogram (e : Extra K) (ss : List M.State) (init : ℕ) :
    (history e ss).foldl (fun p s => max p s.heap.keys.card) init=ss.foldl (fun p s => max p s.heap.keys.card) init := by
  induction ss generalizing e init with
  | nil => rfl
  | cons s ss ih => simp [history,state,ih]

@[simp] theorem call_space (e : Extra K) {s t : M.State} (run : M.Call s t) : (call e run).space=run.space := histogram ..

def routine (P : Routine R F) (K : ℕ) : Routine R (F+K) := ⟨P.labels,P.first,fun i => fields (Fin.castAdd K) (P.code i)⟩

def store (e : Extra K) (s : Store R F) : Store R (F+K) := ⟨s.reg,heap e s.heap⟩

theorem trace (e : Extra K) {s t : M.State} {k p} (walk : Trace M s t k p) :
    ∃ x,Trace (machine M K) (state e s) (state x t) k p := by
  induction walk generalizing e with
  | refl s => exact ⟨e,by simpa [state] using Trace.refl (state e s)⟩
  | @step s t u k p ran _ ih =>
    obtain ⟨x,end_⟩ := ih (stepExtra s e)
    exact ⟨x,by simpa [state] using Trace.step (step e ran) end_⟩
  | weaken _ ht hp ih => obtain ⟨x,out⟩ := ih e;exact ⟨x,out.weaken ht hp⟩

theorem runs (P : Routine R F) (e : Extra K) {s t : Store R F} {k p} (run : P.Runs s t k p) :
    ∃ x,(routine P K).Runs (store e s) (store x t) k p := by
  obtain ⟨last,halt,walk⟩ := run
  obtain ⟨x,tr⟩ := trace e walk
  exact ⟨x,last,by simp [routine,halt,fields],tr⟩

end DCH.PointerMachine.RecordFields
