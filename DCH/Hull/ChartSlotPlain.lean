module

public import DCH.Hull.ChartSlotWrite
import Mathlib.Tactic

/-! Simulation for instructions other than allocation or release.
Arithmetic and comparisons are single steps. The extra register
never aliases an operand, even if the source aliases the destination. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {m frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}
  {s : Host R} {x : Fin R → Word} {i j : Fin P.labels} {t : P.machine.State}

theorem View.put (ok : View H x s m frame mate) (r : Fin R) (w : Word) :
    View H (Function.update x r w) (s.put (reg r) w) m frame mate := by
  refine ⟨ok.union,ok.disjoint,?_,ok.heap,ports_put ok.ports _ _⟩
  simpa [Store.put,Function.update_of_ne (head_ne r).symm] using ok.release

theorem put_step {w : Word} {r : Fin R}
    (ev : Step P (entry P i) (entry P j) s (s.put (reg r) w)) :
    Action P i j s (s.put (reg r) w) :=
  (Trace.step ev (.refl _)).weaken (by decide) (max_le le_rfl le_rfl)

theorem jump_step (ev : Step P (entry P i) (entry P j) s s) : Action P i j s s :=
  (Trace.step ev (.refl _)).weaken (by decide) (max_le le_rfl le_rfl)

theorem ordinary (ok : View H x s m frame mate)
    (ev : P.machine.step ⟨i,x,H⟩=some t)
    (safe : RecordFields.Allowed true (P.code i))
    (no : ∀r j,P.code i≠.alloc r j) :
    ∃u k,Action P i t.pc s u ∧ View t.heap t.reg u k frame mate ∧ k.keys=m.keys ∧ Kept H m mate t.heap k mate := by
  have ports := ok.ports
  cases op : P.code i with
  | halt => simp [PointerMachine.step,Routine.machine,op] at ev
  | release _ _ => simp [RecordFields.Allowed,op] at safe
  | alloc r j => exact (no r j op).elim
  | clear r j | constant _ r j | copy _ r j =>
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst t
    refine ⟨_,_,put_step ?_,ok.put r _,rfl,Kept.refl ..⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,Store.put,ports]
  | arithmetic _ a b r j =>
    cases ha : x a <;> cases hb : x b <;>
      simp [PointerMachine.step,Routine.machine,op,ha,hb] at ev
    subst t
    refine ⟨_,_,put_step ?_,ok.put r _,rfl,Kept.refl ..⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,Store.put,ports,ha,hb]
  | equal a b l r =>
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst t
    refine ⟨_,_,jump_step ?_,ok,rfl,Kept.refl ..⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,ports];congr 1; split_ifs <;> first | apply ite_eq_left;assumption | apply ite_eq_right;assumption
  | less a b l r =>
    cases ha : x a <;> cases hb : x b <;>
      simp [PointerMachine.step,Routine.machine,op,ha,hb] at ev
    subst t
    refine ⟨_,_,jump_step ?_,ok,rfl,Kept.refl ..⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,ports,ha,hb];congr 1; split_ifs <;> first | apply ite_eq_left;assumption | apply ite_eq_right;assumption
  | read p f r j | write p f r j =>
    cases hp : x p <;> simp [PointerMachine.step,Routine.machine,op,hp] at ev
    rename_i a
    cases rd : H.lookup a <;> simp [rd] at ev
    subst t
    first
    | exact write_runs ok op hp rd
    | obtain ⟨u,go,done_⟩ := read_runs ok op hp rd;exact ⟨u,m,go,done_,rfl,Kept.refl ..⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
