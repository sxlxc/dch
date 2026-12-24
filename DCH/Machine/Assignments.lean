module

public import DCH.Machine.Branch
import Mathlib.Tactic

/-! Finite straight-line assignments. Their output register file is
explicit, and every instruction leaves the heap and the other bank intact. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine
namespace Assignment

def execute (s : Store R F) : List (Assignment R) → Option (Store R F)
  | [] => some s
  | a::as => do let t ← a.eval s; execute t as

def sequence (guardReg : Fin R) (F : ℕ) : List (Assignment R) → Routine R F
  | [] => Routine.skip R F
  | a::as => Routine.seq guardReg (a.routine F) (sequence guardReg F as)

theorem eval_heap {a : Assignment R} {s t : Store R F} (ok : a.eval s=some t) : t.heap=s.heap := by
  cases a with
  | arithmetic op x y d =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [eval,hx,hy] at ok
    exact ok ▸ rfl
  | clear _ | copy _ _ | constant _ _ =>
    simp [eval] at ok
    exact ok ▸ rfl

theorem sequence_runs (r : Fin R) (as : List (Assignment R)) {s t : Store R F} (ok : execute s as=some t) :
    (sequence r F as).Runs s t (2*as.length) s.size ∧ t.heap=s.heap := by
  induction as generalizing s with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact ⟨Routine.skip_runs _,rfl⟩
  | cons a as ih =>
    cases first : a.eval s with
    | none => simp [execute,first] at ok
    | some u =>
      have rest : execute u as=some t := by simpa [execute,first] using ok
      obtain ⟨sub,heap⟩ := ih rest
      have same := eval_heap first
      have size : u.size=s.size := congrArg (fun h : Finmap (fun _ : ℕ => Fin F → Word) => h.keys.card) same
      refine ⟨?_,heap.trans same⟩
      simpa [sequence,size,Nat.mul_add,Nat.add_comm] using Routine.seq_runs r (runs first) sub

end Assignment
end DCH.PointerMachine
