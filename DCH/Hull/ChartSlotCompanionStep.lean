module

public import DCH.Hull.ChartSlotCompanionProgram
import Mathlib.Tactic

/-! Each nonallocating instruction takes at most 27 steps including dispatch. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {P : Native R} {s u : Machine R} {x : Fin R → Word}
  {a b : P.machine.State} {y : Fin P.labels} {l : Fin P.labels}
abbrev Step (P : Native R) (i j : Fin P.labels) (s t : Machine R) :=
  (program P).machine.step ((program P).state (entry P i) s)=some ((program P).state (entry P j) t)
abbrev Path (P : Native R) (i j : Fin P.labels) (s t : Machine R) :=
  Trace (program P).machine ((program P).state (entry P i) s) ((program P).state (entry P j) t) 27 (s.size+1)

theorem single (ev : Step P l y s u) (sz : u.size≤s.size+1) : Path P l y s u :=
  (Trace.step ev (.refl _)).weaken (by decide) (max_le (Nat.le_succ _) sz)

theorem put_step {w : Word} {r : Fin R}
    (ev : Step P l y s (s.put (port r) w)) : Path P l y s (s.put (port r) w) :=
  single ev (Nat.le_succ _)

theorem branch_step (ev : Step P l y s s) : Path P l y s s := single ev (Nat.le_succ _)

theorem ordinary {i : Fin P.labels} {t : P.machine.State} (ok : View H x s z xs)
    (ev : P.machine.step ⟨i,x,H⟩=some t)
    (safe : RecordFields.Allowed true (P.code i))
    (no : ∀r j,P.code i≠.alloc r j) :
    ∃u ys,Path P i t.pc s u ∧ View t.heap t.reg u z ys ∧ ys.length≤xs.length+1 := by
  have ports := ok.ports
  cases op : P.code i with
  | halt => simp [PointerMachine.step,Routine.machine,op] at ev
  | release _ _ => simp [RecordFields.Allowed,op] at safe
  | alloc r j => exact (no r j op).elim
  | clear r j | constant _ r j | copy _ r j =>
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst t
    refine ⟨_,_,put_step ?_,ok.put r _,Nat.le_succ _⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,body,dispatch,op,Store.put,ports]
  | arithmetic _ a b r j =>
    cases ha : x a <;> cases hb : x b <;>
      simp [PointerMachine.step,Routine.machine,op,ha,hb] at ev
    subst t
    refine ⟨_,_,put_step ?_,ok.put r _,Nat.le_succ _⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,body,dispatch,op,Store.put,ports,ha,hb]
  | equal a b l r =>
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst t
    refine ⟨_,_,branch_step ?_,ok,Nat.le_succ _⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,body,dispatch,op,ports];congr 1; split_ifs <;> first | apply ite_eq_left;assumption | apply ite_eq_right;assumption
  | less a b l r =>
    cases ha : x a <;> cases hb : x b <;>
      simp [PointerMachine.step,Routine.machine,op,ha,hb] at ev
    subst t
    refine ⟨_,_,branch_step ?_,ok,Nat.le_succ _⟩
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,body,dispatch,op,ports,ha,hb];congr 1; split_ifs <;> first | apply ite_eq_left;assumption | apply ite_eq_right;assumption
  | read p f r j =>
    cases hp : x p <;> simp [PointerMachine.step,Routine.machine,op,hp] at ev
    rename_i a
    cases rd : H.lookup a <;> simp [rd] at ev
    rename_i v
    subst t
    obtain ⟨u,ys,run,post,len⟩ := read_runs ok hp rd f r
    exact ⟨u,ys,embed P (false,p,f,r) (i:=i) (j:=j) (k:=25)
      (by rw [dispatch,op]) (by rw [continuation,op]) run,post,len⟩
  | write p f r j =>
    cases hp : x p <;> simp [PointerMachine.step,Routine.machine,op,hp] at ev
    rename_i a
    cases rd : H.lookup a <;> simp [rd] at ev
    rename_i v
    subst t
    obtain ⟨u,ys,run,post,len⟩ := write_runs ok hp rd f r
    exact ⟨u,ys,embed P (true,p,f,r) (i:=i) (j:=j) (k:=25)
      (by rw [dispatch,op]) (by rw [continuation,op]) run,post,len⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
