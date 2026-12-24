module

public import DCH.FingerTree.UpdateProgram
import Mathlib.Tactic

/-! Registers outside the static write set of a finite program retain
their input values throughout every successful execution. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine
open FingerTree.Code FingerTree.Code.Flow

def Instruction.destination {R F L : Type} : Instruction R F L → Option R
  | .clear r _ | .constant _ r _ | .copy _ r _ | .arithmetic _ _ _ r _ | .alloc r _ | .read _ _ r _ => some r
  | _ => none

theorem step_reg {M : PointerMachine} {s t : M.State} (r : Fin M.registers) (run : M.step s=some t)
    (untouched : (M.code s.pc).destination≠some r) : t.reg r=s.reg r := by
  obtain ⟨pc,reg,heap⟩ := s
  cases op : M.code pc with
  | halt => simp [step,op] at run
  | clear d next | constant _ d next | copy _ d next | alloc d next =>
    have ne : r≠d := fun eq => untouched (by simp [op,Instruction.destination,eq])
    simp [step,op] at run
    subst t; simp [Function.update,ne]
  | equal x y yes no =>
    simp [step,op] at run
    subst t;rfl
  | less x y yes no =>
    cases hx : reg x <;> cases hy : reg y <;> simp [step,op,hx,hy] at run
    subst t;rfl
  | arithmetic a x y d next =>
    have ne : r≠d := fun eq => untouched (by simp [op,Instruction.destination,eq])
    cases hx : reg x <;> cases hy : reg y <;> simp [step,op,hx,hy] at run
    subst t;simp [Function.update,ne]
  | read p f d next =>
    have ne : r≠d := fun eq => untouched (by simp [op,Instruction.destination,eq])
    cases hp : reg p with
    | nil | scalar => simp [step,op,hp] at run
    | ptr addr =>
      cases h : heap.lookup addr <;> simp [step,op,hp,h] at run
      subst t;simp [Function.update,ne]
  | write p f x next =>
    cases hp : reg p with
    | nil | scalar => simp [step,op,hp] at run
    | ptr addr =>
      cases h : heap.lookup addr <;> simp [step,op,hp,h] at run
      subst t;rfl
  | release p next =>
    cases hp : reg p with
    | nil | scalar => simp [step,op,hp] at run
    | ptr addr =>
      by_cases live : addr∈heap <;> simp [step,op,hp,live] at run
      subst t;rfl

theorem trace_reg {M : PointerMachine} {s t : M.State} {k p : ℕ} (r : Fin M.registers)
    (run : Trace M s t k p) (untouched : ∀ pc, (M.code pc).destination≠some r) : t.reg r=s.reg r := by
  induction run with
  | refl => rfl
  | step yes _ ih => exact ih.trans (step_reg r yes (untouched _))
  | weaken _ _ _ ih => exact ih

theorem static_reg {B : Type} [Fintype B] (P : B → Block B) (r : Fin 10)
    (safe : ∀ b, ∀ op∈(P b).ops, ∀ (l : Fin 1), (op.instr l).destination≠some r) :
    ∀ pc, ((machine P).code pc).destination≠some r := by
  have convert {L : Type} (op : Op) (l : L) (sm : (op.instr (0 : Fin 1)).destination≠some r) :
      (op.instr l).destination≠some r := by cases op <;> exact sm
  intro pc
  change (codeAt P _).destination≠some r
  unfold codeAt
  split
  · rename_i h
    exact convert _ _ (safe _ _ (List.getElem_mem h) 0)
  · generalize (P _).jump=j
    cases j <;> simp [Jump.instr,Instruction.destination]

end DCH.PointerMachine
