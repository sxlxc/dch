module

public import DCH.Machine.Branch
import Mathlib.Tactic

/-! Append caller-owned registers to a finite callee. Register relocation
is performed on its instruction text. No saving, copying, or extra heap
records are charged at run time because the two banks are disjoint. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine
open FingerTree.Code.Flow

def Instruction.registers (f : A → B) : Instruction A F L → Instruction B F L
  | .halt => .halt
  | .clear r n => .clear (f r) n
  | .constant v r n => .constant v (f r) n
  | .copy x d n => .copy (f x) (f d) n
  | .arithmetic op x y r n => .arithmetic op (f x) (f y) (f r) n
  | .equal x y l r => .equal (f x) (f y) l r
  | .less x y l r => .less (f x) (f y) l r
  | .alloc r n => .alloc (f r) n
  | .release r n => .release (f r) n
  | .read p j r n => .read (f p) j (f r) n
  | .write p j r n => .write (f p) j (f r) n

def Store.extend (s : Store R F) (extra : Fin K → Word) : Store (R+K) F :=
  ⟨Fin.addCases s.reg extra,s.heap⟩

def Store.base (s : Store (R+K) F) : Store R F :=
  ⟨fun j => s.reg (Fin.castAdd K j),s.heap⟩

def Store.extra (s : Store (R+K) F) : Fin K → Word := fun i => s.reg (Fin.natAdd R i)

@[simp] theorem Store.base_extend (s : Store R F) (extra : Fin K → Word) : (s.extend extra).base=s := by
  cases s
  simp [Store.extend,Store.base]

@[simp] theorem Store.extend_base (s : Store (R+K) F) : s.base.extend s.extra=s := by
  obtain ⟨reg,h⟩ := s
  simp only [Store.extend,Store.base,Store.mk.injEq,and_true]
  funext i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  · simp
  · simp [Store.extra]

def Routine.bank (P : Routine R F) (K : ℕ) : Routine (R+K) F :=
  ⟨P.labels,P.first,fun i => (P.code i).registers (Fin.castAdd K)⟩

def Routine.bankState (P : Routine R F) (extra : Fin K → Word) (s : P.machine.State) : (P.bank K).machine.State :=
  ⟨s.pc,Fin.addCases s.reg extra,s.heap⟩

private theorem extend_put (s : Fin R → Word) (extra : Fin K → Word) (d : Fin R) (w : Word) :
    Function.update (Fin.addCases (motive:=fun _ => Word) s extra) (Fin.castAdd K d) w = Fin.addCases (motive:=fun _ => Word) (Function.update s d w) extra := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases eq : j=d
    · subst j; simp
    · simp [Function.update_of_ne eq,Function.update_of_ne (fun h => eq (Fin.castAdd_inj.mp h))]
  · have ne : Fin.natAdd R j ≠ Fin.castAdd K d := fun e => by have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne ne]

theorem Routine.bank_step (P : Routine R F) (extra : Fin K → Word) {s t : P.machine.State}
    (step : P.machine.step s=some t) :
    (P.bank K).machine.step (P.bankState extra s)=some (P.bankState extra t) := by
  rcases s with ⟨pc,reg,h⟩
  cases op : P.code pc with
  | halt => simp [PointerMachine.step,machine,op] at step
  | less x y yes no =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,machine,op,hx,hy] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,machine,bank,Instruction.registers,bankState]
  | arithmetic ar x y d n =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,machine,op,hx,hy] at step
    subst t
    simp [PointerMachine.step,machine,bank,Instruction.registers,bankState,op,hx,hy,extend_put]
  | read p i r n | write p i r n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,machine,op,hp] at step
    | ptr addr =>
      cases lk : h.lookup addr with
      | none => simp [PointerMachine.step,machine,op,hp,lk] at step
      | some row =>
        simp [PointerMachine.step,machine,op,hp,lk] at step
        subst t
        simp [PointerMachine.step,machine,bank,Instruction.registers,bankState,op,hp,lk,extend_put]
  | release p n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,machine,op,hp] at step
    | ptr addr =>
      by_cases live : addr ∈ h
      · simp [PointerMachine.step,machine,op,hp,live] at step
        subst t
        simp [PointerMachine.step,machine,bank,Instruction.registers,bankState,op,hp,live]
      · simp [PointerMachine.step,machine,op,hp,live] at step
  | equal x y yes no =>
    simp [PointerMachine.step,machine,op] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,machine,bank,Instruction.registers,bankState]
  | clear d n | constant v d n | copy x d n | alloc d n =>
    simp [PointerMachine.step,machine,op] at step
    subst t
    simp [PointerMachine.step,machine,bank,Instruction.registers,bankState,op,State.fresh,extend_put]

theorem Routine.bank_runs (P : Routine R F) (extra : Fin K → Word) {s t : Store R F} {k p}
    (run : P.Runs s t k p) : (P.bank K).Runs (s.extend extra) (t.extend extra) k p := by
  have lift {a b : P.machine.State} {time peak} (walk : Trace P.machine a b time peak) :
      Trace (P.bank K).machine (P.bankState extra a) (P.bankState extra b) time peak := by
    induction walk with
    | refl => exact .refl _
    | step st _ ih => exact .step (P.bank_step extra st) ih
    | weaken _ ht hs ih => exact ih.weaken ht hs
  obtain ⟨last,done_,walk⟩ := run
  exact ⟨last,by simp [bank,done_,Instruction.registers],lift walk⟩

end DCH.PointerMachine
