module

public import DCH.Hull.ChartEpochTicketReserveAcquire
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

theorem filled (v : Row) (a : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update v 0 .nil) 1 .nil) 2 .nil) 3 .nil)
      4 .nil) 5 .nil) 6 (.ptr (a-1))) 7 (.ptr a)=made a := by
  funext j;fin_cases j <;> rfl

theorem issue_runs (old : View z a b s t) (r : Fin R) :
    ∃u,(issue r).Runs t u 24 (t.size+1) ∧
      View z (a+1) (max (a+1) b) (extend s a r) u := by
  obtain ⟨v,go,act⟩ := acquire_runs old r
  obtain ⟨row,slot⟩ := act.slot
  have ptr : v.reg (port r)=.ptr a := (act.ports r).trans (Function.update_self ..)
  let u : Host R := ⟨Function.update v.reg (head R) (.ptr a),t.heap.insert a (made a)⟩
  have exec : (fill r).exec v=some u := by
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,slot,ptr,act.nil_,act.hi,u,filled]
  have run := Routine.seq_runs (head R) go ((fill r).sound (head R) exec).1
  refine ⟨u,run.mono le_rfl (max_le le_rfl go.output_size),old.shape.issue,?_,?_,?_,?_⟩
  · exact fun j => (Function.update_of_ne (port_ne j 0) ..).trans (act.ports j)
  · exact Function.update_self ..
  · exact (Function.update_of_ne (extra_ne (by decide : (1 : Fin 4)≠0)) ..).trans act.free
  exact (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠0)) ..).trans act.nil_

end DCH.PointerMachine.Reserve
