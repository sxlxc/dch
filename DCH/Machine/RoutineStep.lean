module

public import DCH.Machine.Routine
import Mathlib.Tactic

/-! Relocate a single instruction, allowing later labels to dispatch to
different routines. The relative control-flow and every data operand of
the active instruction are preserved. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Routine
open FingerTree.Code.Link

theorem lift_step_at (P Q : Routine R F) (f : Fin P.labels→Fin Q.labels)
    {s t : P.machine.State} (run : P.machine.step s=some t)
    (inst : Q.code (f s.pc)=rename f (P.code s.pc)) :
    Q.machine.step (liftPC P Q f s)=some (liftPC P Q f t) := by
  rcases s with ⟨i,reg,h⟩
  change Q.code (f i)=rename f (P.code i) at inst
  cases op : P.code i with
  | halt => simp [PointerMachine.step,machine,op] at run
  | clear d j | constant _ d j | copy _ d j | alloc d j =>
    simp [PointerMachine.step,machine,op] at run;subst t
    simp [machine,liftPC,PointerMachine.step,inst,op,rename,State.fresh]
  | equal x y yes no =>
    simp [PointerMachine.step,machine,op] at run;subst t
    by_cases eq : reg x=reg y <;> simp [machine,liftPC,PointerMachine.step,inst,op,rename,eq]
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,machine,op,hx,hy] at run
    subst t;simp [machine,liftPC,PointerMachine.step,inst,op,rename,hx,hy,apply_ite]
  | read p _ _ _ | write p _ _ _ =>
    cases hp : reg p <;> simp [PointerMachine.step,machine,op,hp] at run
    rename_i a
    cases rd : h.lookup a <;> simp [rd] at run
    subst t;simp [machine,liftPC,PointerMachine.step,inst,op,rename,hp,rd]
  | release p _ =>
    cases hp : reg p <;> simp [PointerMachine.step,machine,op,hp] at run
    rename_i a
    by_cases live : a∈h <;> simp [guard,live] at run
    subst t;simp [machine,liftPC,PointerMachine.step,inst,op,rename,hp,live]

end DCH.PointerMachine.Routine
