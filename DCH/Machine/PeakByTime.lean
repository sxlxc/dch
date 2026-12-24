module

public import DCH.Machine.Routine
import Mathlib.Tactic

/-! A fixed routine can add at most one live row per instruction. This gives
a second peak bound on the same trace when an epoch has few operations. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine

open FingerTree.Code.Flow

private theorem inserted_card {F : ℕ} (h : Finmap (fun _ : ℕ => Fin F → Word)) (i : ℕ) (r : Fin F → Word) :
    (h.insert i r).keys.card≤h.keys.card+1 := by
  have keys : (h.insert i r).keys=insert i h.keys := by ext; simp [Finmap.mem_keys]
  rw [keys]
  exact Finset.card_insert_le ..

theorem step_size {M : PointerMachine} {s t : M.State} (ok : M.step s=some t) :
    t.heap.keys.card≤s.heap.keys.card+1 := by
  cases op : M.code s.pc with
  | halt => simp [step,op] at ok
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [step,op,hx,hy] at ok
    subst t
    exact Nat.le_succ _
  | read p i r _ | write p i r _ =>
    cases hp : s.reg p with
    | nil | scalar => simp [step,op,hp] at ok
    | ptr a =>
      cases lk : s.heap.lookup a with
      | none => simp [step,op,hp,lk] at ok
      | some row =>
        simp [step,op,hp,lk] at ok
        subst t
        first | exact Nat.le_succ _ | exact inserted_card ..
  | release p _ =>
    cases hp : s.reg p with
    | nil | scalar => simp [step,op,hp] at ok
    | ptr a =>
      by_cases live : a∈s.heap
      · simp [step,op,hp,live] at ok
        subst t
        have sub : (s.heap.erase a).keys ⊆ s.heap.keys := by
          intro i hi
          simp [Finmap.mem_keys] at hi ⊢
          exact hi.2
        exact (Finset.card_le_card sub).trans (Nat.le_succ _)
      · simp [step,op,hp,live] at ok
  | alloc => simp [step,op] at ok;subst t;exact inserted_card ..
  | equal | clear | constant | copy =>
    simp [step,op] at ok
    subst t
    exact Nat.le_succ _

theorem peak_by_time {M : PointerMachine} {s t : M.State} {n p}
    (run : Trace M s t n p) : Trace M s t n (s.heap.keys.card+n) := by
  induction run with
  | refl => exact .refl _
  | step head _ ih =>
    have size := step_size head
    exact (Trace.step head ih).weaken le_rfl (by omega)
  | weaken _ increase _ ih => exact ih.weaken increase (Nat.add_le_add_left increase _)

theorem Routine.Runs.peak_by_time {R F : ℕ} {P : Routine R F} {s t : Store R F} {n p}
    (run : P.Runs s t n p) : P.Runs s t n (s.size+n) := by
  obtain ⟨last,halt,trace⟩ := run
  exact ⟨last,halt,PointerMachine.peak_by_time trace⟩

end DCH.PointerMachine
