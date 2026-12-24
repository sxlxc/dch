module

public import DCH.FingerTree.UpdateProgram
import Mathlib.Tactic

/-! Link two finite pointer programs with identical register and field
layouts. Returning from the first program jumps to the specified entry
of the second. Lifting an execution preserves every heap and instruction. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.Link
open PointerMachine Flow

abbrev Bytecode (n : ℕ) := Fin n → Instruction (Fin 10) (Fin 9) (Fin n)

def rename {R F A B : Type} (f : A → B) : Instruction R F A → Instruction R F B
  | .halt => .halt
  | .clear r n => .clear r (f n)
  | .constant v r n => .constant v r (f n)
  | .copy x y n => .copy x y (f n)
  | .arithmetic op x y r n => .arithmetic op x y r (f n)
  | .equal x y a b => .equal x y (f a) (f b)
  | .less x y a b => .less x y (f a) (f b)
  | .alloc r n => .alloc r (f n)
  | .release r n => .release r (f n)
  | .read p i r n => .read p i r (f n)
  | .write p i r n => .write p i r (f n)

def left {A} (B : ℕ) (i : Fin A) : Fin (A+B) := Fin.castAdd B i
def right (A : ℕ) {B} (i : Fin B) : Fin (A+B) := Fin.natAdd A i

def thenCode {A B} (a : Bytecode A) (b : Bytecode B) (entry : Fin B) : Bytecode (A+B) :=
  Fin.addCases (fun i => match a i with
    | .halt => .equal 0 0 (right A entry) (right A entry)
    | op => rename (left B) op) (fun i => rename (right A) (b i))

@[simp] theorem left_code {A B} (a : Bytecode A) (b : Bytecode B) (entry : Fin B) (i : Fin A) :
    thenCode a b entry (left B i) = match a i with
    | .halt => .equal 0 0 (right A entry) (right A entry)
    | op => rename (left B) op := by simp [thenCode,left]

@[simp] theorem right_code {A B} (a : Bytecode A) (b : Bytecode B) (entry : Fin B) (i : Fin B) :
    thenCode a b entry (right A i) = rename (right A) (b i) := by simp [thenCode,right]

def liftState {A B} {a : Bytecode A} (b : Bytecode B) (f : Fin A → Fin B) (s : (withCode a).State) :
    (withCode b).State := ⟨f s.pc,s.reg,s.heap⟩

theorem lift_step {A B} {a : Bytecode A} (b : Bytecode B) (f : Fin A → Fin B)
    (code : ∀ i, a i ≠ .halt → b (f i) = rename f (a i)) {s t : (withCode a).State}
    (step : (withCode a).step s = some t) :
    (withCode b).step (liftState b f s) = some (liftState b f t) := by
  rcases s with ⟨pc,reg,heap⟩
  have active : a pc ≠ .halt := fun he => by simp [PointerMachine.step,withCode,he] at step
  have inst := code pc active
  change (withCode b).step ⟨f pc,reg,heap⟩ = _
  cases op : a pc with
  | halt => exact (active op).elim
  | less x y yes no =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,withCode,op,hx,hy] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,withCode,rename,liftState]
  | arithmetic ar x y d n =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,withCode,op,hx,hy] at step
    subst t; simp [PointerMachine.step,withCode,inst,op,rename,hx,hy,liftState]
  | read p i r n | write p i r n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,withCode,op,hp] at step
    | scalar v => simp [PointerMachine.step,withCode,op,hp] at step
    | ptr addr =>
      cases lk : heap.lookup addr with
      | none => simp [PointerMachine.step,withCode,op,hp,lk] at step
      | some row =>
        simp [PointerMachine.step,withCode,op,hp,lk] at step; subst t
        simp [PointerMachine.step,withCode,inst,op,rename,hp,lk,liftState]
  | release p n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,withCode,op,hp] at step
    | scalar v => simp [PointerMachine.step,withCode,op,hp] at step
    | ptr addr =>
      by_cases live : addr ∈ heap
      · simp [PointerMachine.step,withCode,op,hp,live] at step; subst t
        simp [PointerMachine.step,withCode,inst,op,rename,hp,live,liftState]
      · simp [PointerMachine.step,withCode,op,hp,live] at step
  | equal x y yes no =>
    simp [PointerMachine.step,withCode,op] at step; subst t
    split_ifs <;> simp_all [PointerMachine.step,withCode,rename,liftState]
  | clear d n | constant v d n | copy x d n | alloc d n =>
    simp [PointerMachine.step,withCode,op] at step; subst t
    simp [PointerMachine.step,withCode,inst,op,rename,liftState,State.fresh]

theorem lift_trace {A B} {a : Bytecode A} (b : Bytecode B) (f : Fin A → Fin B)
    (code : ∀ i, a i ≠ .halt → b (f i) = rename f (a i)) {s t : (withCode a).State} {k p}
    (run : Trace (withCode a) s t k p) : Trace (withCode b) (liftState b f s) (liftState b f t) k p := by
  induction run with
  | refl => exact .refl _
  | step st _ ih => exact .step (lift_step b f code st) ih
  | weaken _ ht hs ih => exact ih.weaken ht hs

theorem first {A B} {a : Bytecode A} (b : Bytecode B) (entry : Fin B) {s t : (withCode a).State} {k p}
    (run : Trace (withCode a) s t k p) :
    Trace (withCode (thenCode a b entry)) (liftState _ (left B) s) (liftState _ (left B) t) k p := by
  apply lift_trace _ _ _ run
  intro i act
  rw [left_code]
  cases e : a i <;> simp_all

theorem second {A B} (a : Bytecode A) {b : Bytecode B} (entry : Fin B) {s t : (withCode b).State} {k p}
    (run : Trace (withCode b) s t k p) :
    Trace (withCode (thenCode a b entry)) (liftState _ (right A) s) (liftState _ (right A) t) k p :=
  lift_trace _ _ (fun i _ => right_code a b entry i) run

theorem transfer {A B} (a : Bytecode A) (b : Bytecode B) (entry : Fin B) (t : (withCode a).State) (stop : a t.pc = .halt) :
    Trace (withCode (thenCode a b entry)) (liftState _ (left B) t)
      ⟨right A entry,t.reg,t.heap⟩ 1 t.heap.keys.card := by
  have he : (withCode (thenCode a b entry)).step (liftState _ (left B) t) = some ⟨right A entry,t.reg,t.heap⟩ := by
    simp [PointerMachine.step,withCode,liftState,stop]
  simpa [liftState] using Trace.step he (Trace.refl _)

/-- The inter-program jump costs one instruction. The bound includes
the shared state at which control transfers. -/
theorem sequence_runs {A B} {a : Bytecode A} {b : Bytecode B} (entry : Fin B)
    {s t : (withCode a).State} {u v : (withCode b).State} {k l p q}
    (ab : Trace (withCode a) s t k p) (bc : Trace (withCode b) u v l q)
    (stop : a t.pc=.halt) (enter : u.pc=entry) (regs : u.reg=t.reg) (heap : u.heap=t.heap) :
    Trace (withCode (thenCode a b entry)) (liftState _ (left B) s) (liftState _ (right A) v)
      (k+1+l) (max (max p t.heap.keys.card) q) := by
  have middle := transfer a b entry t stop
  have eq : (⟨right A entry,t.reg,t.heap⟩ : (withCode (thenCode a b entry)).State) = liftState _ (right A) u := by
    cases u; simp_all [liftState]
  rw [eq] at middle
  exact ((first b entry ab).then_ middle).then_ (second a entry bc)

end DCH.FingerTree.Code.Link
