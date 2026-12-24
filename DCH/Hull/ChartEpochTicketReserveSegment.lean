module

public import DCH.Hull.ChartEpochTicketReserveOrdinary
import Mathlib.Tactic

/-! Popping the inactive suffix is charged to the original pushes. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields)
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}


def Segment (P : Routine R 6) (z b : ℕ) (x y : P.machine.State) (t : Host R) :=
  ∃u c l,View z (high y.heap) c (data y) u ∧
    l+12*high y.heap ≤ 38+12*high x.heap ∧
    Trace (program P).machine ((program P).state (entry P x.pc) t)
      ((program P).state (entry P y.pc) u) l (t.size+1) ∧ u.size≤t.size+1 ∧ b≤c

theorem segment (P : Routine R 6) {x y : P.machine.State}
    (old : View z (high x.heap) b (data x) t)
    (floor : z<high y.heap) (run : P.machine.step x=some y) :
    Segment P z b x y t := by
  by_cases plain : Plain (P.code x.pc)
  · obtain ⟨u,view,go⟩ := ordinary_step P old plain run
    have eq : high y.heap=high x.heap := by rw [high,Arena.ordinary_keys run plain];rfl
    have code : Plain ((program P).machine.code ((program P).state (entry P x.pc) t).pc) := by
      change Plain ((program P).code (label P x.pc _))
      rw [at_label]
      cases op : P.code x.pc <;>
        simp_all only [Plain,body,dispatch,ordinary,RecordFields.routine,Routine.bank,
          RecordFields.fields,Instruction.registers,FingerTree.Code.Link.rename]
    have size : u.size=t.size := congrArg Finset.card (Arena.ordinary_keys go code)
    refine ⟨u,b,1,by rw [eq];exact view,by rw [eq];omega,?_,by omega,le_rfl⟩
    exact (Trace.step go (Trace.refl _)).weaken le_rfl
      (show max t.size u.size≤t.size+1 by omega)
  cases op : P.code x.pc <;> simp [Plain,op] at plain
  · rename_i r j
    simp [PointerMachine.step,Routine.machine,op] at run
    subst y
    obtain ⟨u,go,after_⟩ := issue_runs old r
    have h : high (x.heap.insert x.fresh (fun _ => Word.nil))=high x.heap+1 := by
      rw [high_insert]
      exact max_eq_left (Nat.le_succ _)
    refine ⟨u,max (high x.heap+1) b,26,?_,?_,embed_alloc P op go,go.output_size,le_max_right ..⟩
    · dsimp only;rw [h];exact after_
    dsimp only;rw [h];omega
  · rename_i r j
    cases ptr : x.reg r <;> simp [PointerMachine.step,Routine.machine,op,ptr] at run
    rename_i a
    by_cases mem : a∈x.heap <;> simp [guard,mem] at run
    subst y
    obtain ⟨u,go,after_⟩ := free_runs (r:=r) old ptr mem floor
    have le : high (x.heap.erase a)≤high x.heap := by
      apply Finset.sup_le
      intro i hi
      exact lt (Finmap.mem_erase.mp hi).2
    exact ⟨u,_,_,after_,by dsimp only [data];omega,(embed_release P op go).weaken le_rfl
      (Nat.le_succ _),go.output_size.trans (Nat.le_succ _),le_rfl⟩

end DCH.PointerMachine.Reserve
