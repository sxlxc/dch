module

public import DCH.Machine.HeapRegion
import Mathlib.Tactic

/-! Whole executions, concrete call peaks and finite-register routines in
a caller heap. Adding caller-owned registers and records requires no
additional instructions. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame
open FingerTree.Code.Flow
variable {M : PointerMachine}

theorem execution (frame : Rows M.fields) {s t : M.State} {instructions states}
    (e : M.transitions.Execution s instructions t states) :
    M.transitions.Execution (placeState frame s) instructions (placeState frame t) (states.map (placeState frame)) := by
  induction e with
  | refl => exact .refl _
  | stepL tr _ ih => exact .stepL ⟨tr.1,place_step frame tr.2⟩ ih

def call (frame : Rows M.fields) {s t : M.State} (run : M.Call s t) : M.Call (placeState frame s) (placeState frame t) :=
  ⟨run.instructions,run.states.map (placeState frame),execution frame run.exec,run.halted⟩

@[simp] theorem call_time (frame : Rows M.fields) {s t : M.State} (run : M.Call s t) : (call frame run).time=run.time := rfl

private theorem max_shift (a b c : ℕ) : max (a+c) (b+c)=max a b+c := by omega

private theorem peak (frame : Rows M.fields) (states : List M.State) (start : ℕ) :
    (states.map (placeState frame)).foldl (fun high s => max high s.heap.keys.card) (start+frame.keys.card)=
      states.foldl (fun high s => max high s.heap.keys.card) start+frame.keys.card := by
  induction states generalizing start with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [show (placeState frame s).heap.keys.card=s.heap.keys.card+frame.keys.card from place_size frame s.heap,max_shift,ih]

@[simp] theorem call_space (frame : Rows M.fields) {s t : M.State} (run : M.Call s t) :
    (call frame run).space=run.space+frame.keys.card := by
  have present := run.exec.ss_ne_nil
  change (run.states.map (placeState frame)).foldl (fun high x => max high x.heap.keys.card) 0 = run.states.foldl (fun high x => max high x.heap.keys.card) 0 + frame.keys.card
  cases eq : run.states with
  | nil => exact (present eq).elim
  | cons a rest =>
    simp only [List.map_cons,List.foldl_cons,Nat.zero_max]
    exact place_size frame a.heap ▸ peak frame rest a.heap.keys.card

theorem trace (frame : Rows M.fields) {s t : M.State} {k p} (w : Trace M s t k p) :
    Trace M (placeState frame s) (placeState frame t) k (p+frame.keys.card) := by
  induction w with
  | refl a => exact place_size frame a.heap ▸ Trace.refl _
  | @step a b _ k p step_ _ ih =>
    have z := Trace.step (place_step frame step_) ih
    simpa only [show (placeState frame a).heap.keys.card=a.heap.keys.card+frame.keys.card from place_size frame a.heap,max_shift] using z
  | weaken _ ht hp ih => exact ih.weaken ht (Nat.add_le_add_right hp _)

def placeStore (frame : Rows F) (s : Store R F) : Store R F := ⟨row (shift frame) s.reg,place frame s.heap⟩

theorem routine (P : Routine R F) (frame : Rows F) {s t : Store R F} {k p} (run : P.Runs s t k p) :
    P.Runs (placeStore frame s) (placeStore frame t) k (p+frame.keys.card) := by
  obtain ⟨last,h,walk⟩ := run
  exact ⟨last,h,trace (M:=P.machine) frame walk⟩

theorem bank (P : Routine R F) (frame : Rows F) (extra : Fin K→Word) {s t : Store R F} {k p} (run : P.Runs s t k p) :
    (P.bank K).Runs ((placeStore frame s).extend extra) ((placeStore frame t).extend extra) k (p+frame.keys.card) :=
  P.bank_runs extra (routine P frame run)

end DCH.PointerMachine.HeapFrame
