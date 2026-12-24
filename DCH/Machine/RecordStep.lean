module

public import DCH.Machine.RecordFields
import Mathlib.Tactic

/-! Executing the same instruction on widened physical records modifies
only its original field. Allocation clears all additional fields, even
when the allocator reuses a released address. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.RecordFields
open HeapFrame
variable {M : PointerMachine}
set_option backward.isDefEq.respectTransparency false

def stepExtra (s : M.State) (e : Extra K) := match M.code s.pc with
  | .alloc _ _ => cleared e s.fresh
  | _ => e

theorem keep {s : M.State} (e : Extra K) {a : ℕ} (alive : a∈s.heap.keys) : stepExtra s e a=e a := by
  cases op : M.code s.pc <;> simp only [stepExtra,op]
  exact Function.update_of_ne (show a≠s.fresh from fun eq => fresh_not_mem s (eq ▸ alive)) ..

theorem step (e : Extra K) {s t : M.State} (run : M.step s=some t) :
    (machine M K).step (state e s)=some (state (stepExtra s e) t) := by
  cases op : M.code s.pc with
  | halt => simp [PointerMachine.step,op] at run
  | clear dst next | constant value dst next | copy src dst next | equal x y yes no =>
    simp [PointerMachine.step,op] at run;subst t
    simp [PointerMachine.step,state,machine,op,stepExtra,fields]
  | arithmetic ar x y dst next | less x y yes no =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at run
    subst t;simp [PointerMachine.step,state,machine,op,stepExtra,fields,hx,hy]
  | alloc dst next =>
    simp [PointerMachine.step,op] at run;subst t
    have fresh : (state e s).fresh=s.fresh := by change (heap e s.heap).keys.sup Nat.succ=_;rw [keys];rfl
    change ({ pc:=s.pc,reg:=s.reg,heap:=heap e s.heap } : (machine M K).State).fresh=s.fresh at fresh
    simp [PointerMachine.step,state,machine,op,stepExtra,fields,allocate e s.heap s.fresh (fresh_not_mem s)]
    rw [fresh]
    exact ⟨rfl,rfl⟩
  | release ptr next =>
    cases which : s.reg ptr with
    | nil => simp [PointerMachine.step,op,which] at run
    | scalar v => simp [PointerMachine.step,op,which] at run
    | ptr a =>
      by_cases live : a∈s.heap
      · simp [PointerMachine.step,op,which,live] at run;subst t
        have lv : a∈heap e s.heap := by change a∈(heap e s.heap).keys;rw [keys];exact live
        simp [PointerMachine.step,state,machine,op,stepExtra,fields,which,erase]
        simp [guard,lv]
      · simp [PointerMachine.step,op,which,live] at run
  | read ptr field dst next | write ptr field src next =>
    cases which : s.reg ptr with
    | nil => simp [PointerMachine.step,op,which] at run
    | scalar v => simp [PointerMachine.step,op,which] at run
    | ptr a =>
      cases lk : s.heap.lookup a with
      | none => simp [PointerMachine.step,op,which,lk] at run
      | some r =>
        simp [PointerMachine.step,op,which,lk] at run;subst t
        first
        | solve | simp [PointerMachine.step,state,machine,op,stepExtra,fields,which,lk]
        | simp [PointerMachine.step,state,machine,op,stepExtra,fields,which,lk,put,write]

end DCH.PointerMachine.RecordFields
