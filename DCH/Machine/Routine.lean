module

public import DCH.FingerTree.Link
import Mathlib.Tactic

/-! Finite routines with a common register and field layout. A call can be
sequenced or branched to inline other finite programs on the same store.
The instruction count includes each jump between linked pieces. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine

open FingerTree.Code.Flow

structure Store (R F : ℕ) where
  reg : Fin R → Word
  heap : Finmap (fun _ : ℕ => Fin F → Word)

def Store.size (m : Store R F) := m.heap.keys.card

structure Routine (R F : ℕ) where
  labels : ℕ
  first : Fin labels
  code : Fin labels → Instruction (Fin R) (Fin F) (Fin labels)

namespace Routine

abbrev machine (P : Routine R F) : PointerMachine := ⟨R,F,P.labels,P.code⟩

def state (P : Routine R F) (pc : Fin P.labels) (m : Store R F) : P.machine.State := ⟨pc,m.reg,m.heap⟩

def Runs (P : Routine R F) (s t : Store R F) (time peak : ℕ) : Prop :=
  ∃ last, P.code last=.halt ∧ Trace P.machine (P.state P.first s) (P.state last t) time peak

def liftPC (P Q : Routine R F) (f : Fin P.labels → Fin Q.labels) (s : P.machine.State) : Q.machine.State :=
  ⟨f s.pc,s.reg,s.heap⟩

theorem lift_step (P Q : Routine R F) (f : Fin P.labels → Fin Q.labels)
    (code : ∀ i, P.code i ≠ .halt → Q.code (f i) = FingerTree.Code.Link.rename f (P.code i))
    {s t : P.machine.State} (step : P.machine.step s = some t) :
    Q.machine.step (liftPC P Q f s) = some (liftPC P Q f t) := by
  rcases s with ⟨pc,reg,heap⟩
  have active : P.code pc ≠ .halt := fun he => by simp [PointerMachine.step,machine,he] at step
  have inst := code pc active
  change Q.machine.step ⟨f pc,reg,heap⟩ = _
  cases op : P.code pc with
  | halt => exact (active op).elim
  | less x y yes no =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,machine,op,hx,hy] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,machine,FingerTree.Code.Link.rename,liftPC]
  | arithmetic ar x y d n =>
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,machine,op,hx,hy] at step
    subst t
    simp [PointerMachine.step,machine,inst,op,FingerTree.Code.Link.rename,hx,hy,liftPC]
  | read p i r n | write p i r n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,machine,op,hp] at step
    | ptr addr =>
      cases lk : heap.lookup addr with
      | none => simp [PointerMachine.step,machine,op,hp,lk] at step
      | some row =>
        simp [PointerMachine.step,machine,op,hp,lk] at step
        subst t
        simp [PointerMachine.step,machine,inst,op,FingerTree.Code.Link.rename,hp,lk,liftPC]
  | release p n =>
    cases hp : reg p with
    | nil => simp [PointerMachine.step,machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,machine,op,hp] at step
    | ptr addr =>
      by_cases live : addr ∈ heap
      · simp [PointerMachine.step,machine,op,hp,live] at step
        subst t
        simp [PointerMachine.step,machine,inst,op,FingerTree.Code.Link.rename,hp,live,liftPC]
      · simp [PointerMachine.step,machine,op,hp,live] at step
  | equal x y yes no =>
    simp [PointerMachine.step,machine,op] at step
    subst t
    split_ifs <;> simp_all [PointerMachine.step,machine,FingerTree.Code.Link.rename,liftPC]
  | clear d n | constant v d n | copy x d n | alloc d n =>
    simp [PointerMachine.step,machine,op] at step
    subst t
    simp [PointerMachine.step,machine,inst,op,FingerTree.Code.Link.rename,liftPC,State.fresh]

theorem lift_trace (P Q : Routine R F) (f : Fin P.labels → Fin Q.labels)
    (code : ∀ i, P.code i ≠ .halt → Q.code (f i) = FingerTree.Code.Link.rename f (P.code i))
    {s t : P.machine.State} {k p} (walk : Trace P.machine s t k p) :
    Trace Q.machine (liftPC P Q f s) (liftPC P Q f t) k p := by
  induction walk with
  | refl => exact .refl _
  | step st _ ih => exact .step (lift_step P Q f code st) ih
  | weaken _ ht hs ih => exact ih.weaken ht hs

private theorem last_le {M : PointerMachine} {s t : M.State} {k p} (walk : Trace M s t k p) :
    t.heap.keys.card ≤ p := by
  induction walk with
  | refl => exact le_rfl
  | step _ _ ih => exact ih.trans (le_max_right ..)
  | weaken _ _ hs ih => exact ih.trans hs

theorem Runs.output_size {P : Routine R F} {s t : Store R F} {k p} (run : P.Runs s t k p) : t.size ≤ p := by
  obtain ⟨_,_,walk⟩ := run
  exact last_le walk

theorem Runs.input_size {P : Routine R F} {s t : Store R F} {k p} (run : P.Runs s t k p) : s.size ≤ p := by
  have first {M : PointerMachine} {a b : M.State} {n j} (w : Trace M a b n j) : a.heap.keys.card ≤ j := by
    induction w with
    | refl => exact le_rfl
    | step => exact le_max_left ..
    | weaken _ _ hp ih => exact ih.trans hp
  obtain ⟨_,_,walk⟩ := run
  exact first walk

theorem Runs.mono {P : Routine R F} {s t k p k' p'} (run : P.Runs s t k p) (ht : k ≤ k') (hs : p ≤ p') :
    P.Runs s t k' p' := by
  obtain ⟨last,h,walk⟩ := run
  exact ⟨last,h,walk.weaken ht hs⟩

def skip (R F : ℕ) : Routine R F := ⟨1,0,fun _ => .halt⟩

theorem skip_runs (m : Store R F) : (skip R F).Runs m m 0 m.size := ⟨(skip R F).first,rfl,.refl _⟩

def seq (guardReg : Fin R) (P Q : Routine R F) : Routine R F where
  labels := P.labels+Q.labels
  first := Fin.castAdd Q.labels P.first
  code := Fin.addCases (fun i => match P.code i with
    | .halt => .equal guardReg guardReg (Fin.natAdd P.labels Q.first) (Fin.natAdd P.labels Q.first)
    | op => FingerTree.Code.Link.rename (Fin.castAdd Q.labels) op)
    (fun i => FingerTree.Code.Link.rename (Fin.natAdd P.labels) (Q.code i))

theorem seq_runs (r : Fin R) {P Q : Routine R F} {s t u : Store R F} {k l p q}
    (first : P.Runs s t k p) (second : Q.Runs t u l q) :
    (seq r P Q).Runs s u (k+1+l) (max p q) := by
  obtain ⟨a,done₁,walk₁⟩ := first
  obtain ⟨b,done₂,walk₂⟩ := second
  let W := seq r P Q
  let left := Fin.castAdd Q.labels (n:=P.labels)
  let right := Fin.natAdd P.labels (m:=Q.labels)
  have before := lift_trace P W left (fun i live => by
    cases hi : P.code i <;> simp_all [W,seq,left]) walk₁
  have after := lift_trace Q W right (fun i _ => by simp [W,seq,right]) walk₂
  have peak : t.size ≤ p := last_le walk₁
  have jmp : W.machine.step (W.state (left a) t) = some (W.state (right Q.first) t) := by
    simp [W,seq,machine,state,PointerMachine.step,left,right,done₁]
  have jump := Trace.step jmp (Trace.refl _)
  refine ⟨right b,by simp [seq,right,done₂,FingerTree.Code.Link.rename],?_⟩
  have walk := (before.then_ jump).then_ after
  exact walk.weaken le_rfl (by simpa [state,Store.size,max_assoc] using
    (show max (max p (max t.size t.size)) q ≤ max p q by omega))

end Routine
end DCH.PointerMachine
