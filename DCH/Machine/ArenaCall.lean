module

public import DCH.Machine.ArenaSimulation
public import DCH.Machine.ArenaSweep
import Mathlib.Tactic

/-! Whole native calls with region ownership. The peak is identical to
the original run, even in the presence of interleaved caller rows. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open HeapFrame RecordFields Protection FingerTree.Code.Flow
open scoped Classical

private theorem initial_size {M : PointerMachine} {a b : M.State} {k p} (walk : Trace M a b k p) :
    a.heap.keys.card≤p := by
  induction walk with
  | refl => exact le_rfl
  | step => exact le_max_left ..
  | weaken _ _ cap ih => exact ih.trans cap

theorem trace (P : Routine R F) {a b : P.machine.State} {k p D G s e xs}
    (walk : Trace P.machine a b k p) (old : View D (data a) s e xs) (guarded : Guard G (data a)) (covers : D⊆G) :
    ∃ t g ys,View D (data b) t g ys ∧ Guard G (data b) ∧ Same G (data a) (data b) ∧ (∀i∈D,g i=e i) ∧
      Trace (program P).machine ((program P).state (entry P a.pc) s) ((program P).state (entry P b.pc) t) (18*k) p := by
  induction walk generalizing s e xs with
  | refl a =>
    refine ⟨s,e,xs,old,guarded,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    have h : s.heap.keys.card=a.heap.keys.card := by simp [old.heap,data]
    exact (Trace.refl _).weaken (by simp) h.le
  | @step a b z k p st tail ih =>
    obtain ⟨t,f,ys,view,kept,first⟩ := segment P old guarded covers st
    obtain ⟨mid,unchanged⟩ := Protection.step guarded st
    obtain ⟨u,g,zs,end_,closed,rest,last_,tr⟩ := ih view mid
    have cap := initial_size tail
    exact ⟨u,g,zs,end_,closed,fun i hi => (rest i hi).trans (unchanged i hi),fun i hi => (last_ i hi).trans (kept i hi),
      (first.then_ tr).weaken (by omega) (by omega)⟩
  | weaken _ lower upper ih =>
    obtain ⟨t,g,ys,view,closed,same,kept,run⟩ := ih old guarded
    exact ⟨t,g,ys,view,closed,same,kept,run.weaken (Nat.mul_le_mul_left _ lower) upper⟩

theorem runs (P : Routine R F) {a b : Store R F} {k p D G s e xs}
    (run : P.Runs a b k p) (old : View D a s e xs) (guarded : Guard G a) (covers : D⊆G) :
    ∃ t g ys,View D b t g ys ∧ Guard G b ∧ Same G a b ∧ (∀i∈D,g i=e i) ∧
      (program P).Runs s t (18*k) p ∧ (∀i∈D,t.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨j,halt,walk⟩ := run
  obtain ⟨t,g,ys,view,closed,same,kept,actual⟩ := trace P walk old guarded covers
  refine ⟨t,g,ys,view,closed,same,kept,⟨entry P j,?_,actual⟩,?_⟩
  · simp [entry,body,dispatch,ordinary,RecordFields.routine,Routine.bank,halt,RecordFields.fields,Instruction.registers,FingerTree.Code.Link.rename];rfl
  · intro i hi
    simp only [old.heap,view.heap,RecordFields.lookup,kept i hi]
    exact congrArg (Option.map (fun x => extend x (e i))) (same i (covers hi))

end DCH.PointerMachine.Arena
