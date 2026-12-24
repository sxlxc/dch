module

public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Embed routine registers at arbitrary distinct fixed positions in a
larger caller. Every field instruction, branch and allocation retains its
original semantics. Registers outside the embedding stay in the caller. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.RegisterMap
open FingerTree.Code.Flow
open scoped Classical

def words (ι : Fin R ↪ Fin S) (extra : Fin S→Word) (reg : Fin R→Word) (j : Fin S) : Word :=
  if h : ∃ i,ι i=j then reg (Classical.choose h) else extra j

@[simp] theorem inside (ι : Fin R ↪ Fin S) (e : Fin S→Word) (r : Fin R→Word) (i : Fin R) :
    words ι e r (ι i)=r i := by
  have h : ∃ k,ι k=ι i := ⟨i,rfl⟩
  simp only [words,dite_eq_left h,ι.injective (Classical.choose_spec h)]

theorem outside (ι : Fin R ↪ Fin S) (e : Fin S→Word) (r : Fin R→Word) {i} (ne : ∀j,ι j≠i) :
    words ι e r i=e i := by simp [words,ne]

private theorem put (ι : Fin R ↪ Fin S) (e : Fin S→Word) (r : Fin R→Word) (d : Fin R) (w : Word) :
    Function.update (words ι e r) (ι d) w=words ι e (Function.update r d w) := by
  funext j
  by_cases mem : ∃ i,ι i=j
  · obtain ⟨i,rfl⟩ := mem
    by_cases eq : i=d
    · subst i;simp
    · simp [Function.update_of_ne eq,Function.update_of_ne (fun h => eq (ι.injective h))]
  · have ne : ∀i,ι i≠j := fun i h => mem ⟨i,h⟩
    simp [outside ι e _ ne,Function.update_of_ne (Ne.symm (ne d))]

def store (ι : Fin R ↪ Fin S) (e : Fin S→Word) (s : Store R F) : Store S F := ⟨words ι e s.reg,s.heap⟩
def gather (ι : Fin R ↪ Fin S) (s : Store S F) : Store R F := ⟨s.reg ∘ ι,s.heap⟩
@[simp] theorem gather_store (ι : Fin R ↪ Fin S) (e : Fin S→Word) (s : Store R F) : gather ι (store ι e s)=s := by
  cases s; simp [gather,store,Function.comp_def]
@[simp] theorem store_gather (ι : Fin R ↪ Fin S) (s : Store S F) : store ι s.reg (gather ι s)=s := by
  cases s with
  | mk reg h =>
    simp only [store,gather,Store.mk.injEq,and_true]
    funext j
    by_cases k : ∃ i,ι i=j
    · obtain ⟨i,rfl⟩ := k;simp
    · exact outside ι reg _ (fun i eq => k ⟨i,eq⟩)
def program (P : Routine R F) (ι : Fin R ↪ Fin S) : Routine S F :=
  ⟨P.labels,P.first,fun j => (P.code j).registers ι⟩
def state (P : Routine R F) (ι : Fin R ↪ Fin S) (e : Fin S→Word) (s : P.machine.State) : (program P ι).machine.State :=
  ⟨s.pc,words ι e s.reg,s.heap⟩

theorem step (P : Routine R F) (ι : Fin R ↪ Fin S) (extra : Fin S → Word) {s t : P.machine.State}
    (step : P.machine.step s=some t) :
    (program P ι).machine.step (state P ι extra s)=some (state P ι extra t) := by
  rcases s with ⟨pc,reg,h⟩
  cases op : P.code pc with
  | halt => simp [PointerMachine.step,Routine.machine,op] at step
  | less x y yes no =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,Routine.machine,op,hx,hy] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,Routine.machine,program,Instruction.registers,state]
  | arithmetic ar x y d n =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,Routine.machine,op,hx,hy] at step
    subst t
    simp [PointerMachine.step,Routine.machine,program,Instruction.registers,state,op,hx,hy,put]
  | read p i r n | write p i r n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | ptr addr =>
      cases lk : h.lookup addr with
      | none => simp [PointerMachine.step,Routine.machine,op,hp,lk] at step
      | some row =>
        simp [PointerMachine.step,Routine.machine,op,hp,lk] at step
        subst t
        simp [PointerMachine.step,Routine.machine,program,Instruction.registers,state,op,hp,lk,put]
  | release p n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | ptr addr =>
      by_cases live : addr ∈ h
      · simp [PointerMachine.step,Routine.machine,op,hp,live] at step
        subst t
        simp [PointerMachine.step,Routine.machine,program,Instruction.registers,state,op,hp,live]
      · simp [PointerMachine.step,Routine.machine,op,hp,live] at step
  | equal x y yes no =>
    simp [PointerMachine.step,Routine.machine,op] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,Routine.machine,program,Instruction.registers,state]
  | clear d n | constant v d n | copy x d n | alloc d n =>
    simp [PointerMachine.step,Routine.machine,op] at step
    subst t
    simp [PointerMachine.step,Routine.machine,program,Instruction.registers,state,op,State.fresh,put]

theorem runs (P : Routine R F) (ι : Fin R ↪ Fin S) (extra : Fin S → Word) {s t : Store R F} {k p}
    (run : P.Runs s t k p) : (program P ι).Runs (store ι extra s) (store ι extra t) k p := by
  have lift {a b : P.machine.State} {time peak} (walk : Trace P.machine a b time peak) :
      Trace (program P ι).machine (state P ι extra a) (state P ι extra b) time peak := by
    induction walk with
    | refl => exact .refl _
    | step st _ ih => exact .step (step P ι extra st) ih
    | weaken _ ht hs ih => exact ih.weaken ht hs
  obtain ⟨last,done_,walk⟩ := run
  exact ⟨last,by simp [program,done_,Instruction.registers],lift walk⟩

end DCH.PointerMachine.RegisterMap
