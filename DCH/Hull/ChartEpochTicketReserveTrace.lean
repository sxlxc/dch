module

public import DCH.Hull.ChartEpochTicketReserveSegment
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



variable {D : Finset ℕ} {cost peak : ℕ}

theorem trace (P : Routine R 6) {x y : P.machine.State}
    (path : Trace P.machine x y cost peak) (old : View z (high x.heap) b (data x) t)
    (guarded : Guard D (data x)) (marker : z∈D) :
    ∃u c l,View z (high y.heap) c (data y) u ∧
      l+12*high y.heap ≤ 38*cost+12*high x.heap ∧
      Trace (program P).machine ((program P).state (entry P x.pc) t)
        ((program P).state (entry P y.pc) u) l (t.size+cost) := by
  induction path generalizing b t with
  | refl x => exact ⟨t,b,0,old,by omega,.refl _⟩
  | @step x y v k p run path ih =>
    have ok := (Protection.step guarded run).1
    have floor : z<high y.heap := lt (ok.live marker)
    obtain ⟨u,c,l,more,pay,first,size,_⟩ := segment P old floor run
    obtain ⟨w,d,j,last,paid,rest⟩ := ih more ok
    exact ⟨w,d,l+j,last,by omega,(first.then_ rest).weaken le_rfl (by omega)⟩
  | weaken _ low _ ih =>
    obtain ⟨w,d,j,last,paid,go⟩ := ih old guarded
    exact ⟨w,d,j,last,by omega,go.weaken le_rfl (by omega)⟩

theorem runs (P : Routine R 6) {u : State R} (path : P.Runs s u cost peak)
    (old : View z (high s.heap) b s t) (guarded : Guard D s) (marker : z∈D)
    (start : high s.heap=z+1) :
    ∃w c,(program P).Runs t w (38*cost) (t.size+cost) ∧ View z (high u.heap) c u w := by
  obtain ⟨j,halt,walk⟩ := path
  obtain ⟨w,c,l,last,paid,go⟩ := trace P walk old guarded marker
  have low : z<high u.heap := last.shape.low
  change l+12*high u.heap≤38*cost+12*high s.heap at paid
  refine ⟨w,c,⟨entry P j,?_,go.weaken (by omega) le_rfl⟩,last⟩
  simp [entry,body,dispatch,ordinary,RecordFields.routine,Routine.bank,halt,RecordFields.fields,
    Instruction.registers,FingerTree.Code.Link.rename];rfl

end DCH.PointerMachine.Reserve
