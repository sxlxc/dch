module

public import DCH.Parametric.SecondaryPublish
import Mathlib.Tactic

/-! Read the live population of a resident from its physical input list.
This count is used only on deletion, which already rebuilds the base. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine FingerTree.Code.Flow Incremental
open scoped Classical

def count : Routine 39 6 := ⟨4,0,![.equal 4 6 3 1,.read 4 2 4 2,.arithmetic .add 7 8 7 0,.halt]⟩

theorem count_runs (s : Mem) (xs : List InputRows.Cell) (n : ℕ) (rows : InputRows.Cells s.heap xs)
    (ptr : s.reg 4=InputRows.front xs) (zero : s.reg 6=.nil) (value : s.reg 7=.scalar n) (one : s.reg 8=.scalar 1) :
    ∃ t,count.Runs s t (3*xs.length+1) s.size ∧ t.heap=s.heap ∧ t.reg 7=.scalar (n+xs.length : ℕ) ∧
      ∀i,i≠4 → i≠7 → t.reg i=s.reg i := by
  induction xs generalizing s n with
  | nil =>
    have stop : count.machine.step (count.state (0 : Fin 4) s)=some (count.state (3 : Fin 4) s) := by
      simp [count,Routine.machine,Routine.state,PointerMachine.step,ptr,InputRows.front,zero]
    exact ⟨s,⟨(3 : Fin 4),rfl,(Trace.step stop (.refl _)).weaken le_rfl (by simp [Routine.state,Store.size])⟩,
      rfl,by simpa using value,fun _ _ _ => rfl⟩
  | cons a xs ih =>
    let m := s.put 4 (InputRows.front xs)
    let b := m.put 7 (.scalar (n+1 : ℕ))
    have first : count.machine.step (count.state (0 : Fin 4) s)=some (count.state (1 : Fin 4) s) := by
      simp [count,Routine.machine,Routine.state,PointerMachine.step,ptr,InputRows.front,zero]
    have read : count.machine.step (count.state (1 : Fin 4) s)=some (count.state (2 : Fin 4) m) := by
      simp [count,Routine.machine,Routine.state,PointerMachine.step,ptr,InputRows.front,rows.1,InputRows.row,m,Store.put]
    have add : count.machine.step (count.state (2 : Fin 4) m)=some (count.state (0 : Fin 4) b) := by
      simp [count,Routine.machine,Routine.state,PointerMachine.step,m,b,Store.put,value,one,Arithmetic.eval]
    obtain ⟨u,⟨j,halt,path⟩,heap,total,regs⟩ := ih b (n+1) rows.2 rfl zero rfl one
    have full := Trace.step first (Trace.step read (Trace.step add path))
    refine ⟨u,⟨j,halt,full.weaken (by simp;omega) (by simp [Routine.state,Store.size,b,m,Store.put])⟩,
      heap,by rw [total];congr 2;simp;omega,?_⟩
    intro i ni nj;exact (regs i ni nj).trans (by simp [b,m,Store.put,ni,nj])

end DCH.Parametric.SecondaryHeader
