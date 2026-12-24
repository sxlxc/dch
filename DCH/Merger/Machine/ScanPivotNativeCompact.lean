module

public import DCH.Merger.Machine.ScanPivotNativeCall
public import DCH.Machine.RegisterMap
public import DCH.Merger.Machine.ReplaceReturn
import Mathlib.Tactic

/-! Restrict a routine to the registers its instruction text actually addresses. The trace, allocations, clock and space bound are unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical


namespace Compact
variable {M N F : ℕ}

structure File (M N : ℕ) where
  image : Fin N → Fin M
  code : Fin M → Fin N
  inverse : Function.LeftInverse code image

def uses {L : Type} {J : Type} : Instruction (Fin M) J L → List (Fin M)
  | .halt => []
  | .clear d _ | .constant _ d _ | .alloc d _ | .release d _ => [d]
  | .copy i j _ | .equal i j _ _ | .less i j _ _ | .read i _ j _ | .write i _ j _ => [i,j]
  | .arithmetic _ x y r _ => [x,y,r]

variable (f : File M N) (P : Routine M F)

def Fits := ∀j,∀i∈uses (P.code j),f.image (f.code i)=i

def narrow : Routine N F := ⟨P.labels,P.first,fun j => (P.code j).registers f.code⟩
def select (s : Store M F) : Store N F := ⟨s.reg ∘ f.image,s.heap⟩
def shrink (s : P.machine.State) : (narrow f P).machine.State := ⟨s.pc,s.reg ∘ f.image,s.heap⟩

theorem put {i : Fin M} (ok : f.image (f.code i)=i) (r : Fin M → Word) (w : Word) :
    Function.update (r ∘ f.image) (f.code i) w=Function.update r i w ∘ f.image := by
  funext j
  by_cases eq : j=f.code i
  · simp [eq,ok]
  · have ne : f.image j≠i := fun h => eq ((f.inverse j).symm.trans (congrArg _ h))
    simp [Function.update_of_ne eq,Function.update_of_ne ne]

theorem step (fit : Fits f P) {s t : P.machine.State}
    (step : P.machine.step s=some t) :
    (narrow f P).machine.step (shrink f P s)=some (shrink f P t) := by
  rcases s with ⟨pc,reg,h⟩
  have ok := fit pc
  cases op : P.code pc <;> simp only [op,uses,List.mem_cons,List.not_mem_nil,or_false] at ok
  case halt => simp [PointerMachine.step,Routine.machine,op] at step
  case less x y yes no =>
    have a := ok x (.inl rfl)
    have b := ok y (.inr rfl)
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,Routine.machine,op,hx,hy] at step
    subst t
    simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,a,b,hx,hy]
  case arithmetic ar x y d n =>
    have a := ok x (.inl rfl)
    have b := ok y (.inr (.inl rfl))
    have c := ok d (.inr (.inr rfl))
    cases hx : reg x <;> cases hy : reg y <;> simp [PointerMachine.step,Routine.machine,op,hx,hy] at step
    subst t
    simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,a,b,hx,hy,put f c]
  case read p i r n | write p i r n =>
    have a := ok p (.inl rfl)
    have b := ok r (.inr rfl)
    cases hp : reg p with
    | nil => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | scalar v => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | ptr addr =>
      cases lk : h.lookup addr with
      | none => simp [PointerMachine.step,Routine.machine,op,hp,lk] at step
      | some row =>
        simp [PointerMachine.step,Routine.machine,op,hp,lk] at step
        subst t
        simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,a,b,hp,lk,put f b]
  case release p n =>
    have a := ok p rfl
    cases hp : reg p with
    | nil | scalar => simp [PointerMachine.step,Routine.machine,op,hp] at step
    | ptr addr =>
      by_cases live : addr ∈ h
      · simp [PointerMachine.step,Routine.machine,op,hp,live] at step
        subst t
        simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,a,hp,live]
      · simp [PointerMachine.step,Routine.machine,op,hp,live] at step
  case equal x y yes no =>
    have a := ok x (.inl rfl)
    have b := ok y (.inr rfl)
    simp [PointerMachine.step,Routine.machine,op] at step
    subst t
    simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,a,b]
  case copy x d n =>
    have a := ok x (.inl rfl)
    have b := ok d (.inr rfl)
    simp [PointerMachine.step,Routine.machine,op] at step
    subst t
    simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,a,put f b]
  case clear d n | constant v d n | alloc d n =>
    have a := ok d rfl
    simp [PointerMachine.step,Routine.machine,op] at step
    subst t
    simp [PointerMachine.step,Routine.machine,narrow,Instruction.registers,shrink,op,State.fresh,put f a]

theorem runs (fit : Fits f P) {s t : Store M F} {k p} (run : P.Runs s t k p) :
    (narrow f P).Runs (select f s) (select f t) k p := by
  have lift {a b : P.machine.State} {time peak} (walk : Trace P.machine a b time peak) :
      Trace (narrow f P).machine (shrink f P a) (shrink f P b) time peak := by
    induction walk with
    | refl => exact .refl _
    | step st _ ih => exact .step (step f P fit st) ih
    | weaken _ ht hs ih => exact ih.weaken ht hs
  obtain ⟨last,done_,walk⟩ := run
  exact ⟨last,by simp [narrow,done_,Instruction.registers],lift walk⟩

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
