module

public import DCH.Hull.ChartEpochTicketReserveSlide
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

def retire (r : Fin R) : Steps R :=
  ops [.write (port r) 7 (null R),.read (head R) 7 (next R)]
def free (r : Fin R) : Op R := .seq (head R) ((retire r).code (head R)) (compact R)

def erased (s : State R) (i : ℕ) : State R := ⟨s.reg,s.heap.erase i⟩

theorem free_runs (old : View z a b s t) {r : Fin R} (ptr : s.reg r=.ptr i)
    (mem : i∈s.heap) (floor : z<high (s.heap.erase i)) :
    ∃u,(free r).Runs t u (12*(a-high (s.heap.erase i))+6) t.size ∧
      View z (high (s.heap.erase i)) b (erased s i) u := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (old.shape.sub mem)
  let start := erased s i
  let flag := marked start.heap (a-1)
  let now : Host R := ⟨Function.update t.reg (next R) flag,
    t.heap.insert i (Function.update v 7 .nil)⟩
  have shape : Shape z a b start.heap now.heap := old.shape.retire rd
  obtain ⟨w,hit,tag⟩ := read_top shape
  have fetch : (retire r).exec t=some now := by
    have loc := (old.ports r).trans ptr
    change (t.heap.insert i (Function.update v 7 .nil)).lookup (a-1)=some w at hit
    simp [retire,ops,Script.exec,Atom.exec,Store.put,loc,rd,old.nil_,old.hi,hit,tag,now,flag]
  have go : ((retire r).code (head R)).Runs t now 4 t.size :=
    ((retire r).sound _ fetch).1
  have ready : Ready z a b start now := by
    refine ⟨⟨shape,fun r => (Function.update_of_ne (port_ne r 2) ..).trans (old.ports r),
      (Function.update_of_ne (extra_ne (by decide : (0 : Fin 4)≠2)) ..).trans old.hi,
      (Function.update_of_ne (extra_ne (by decide : (1 : Fin 4)≠2)) ..).trans old.free,
      (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠2)) ..).trans old.nil_⟩,
      Function.update_self ..⟩
  obtain ⟨u,run,last⟩ := compact_runs ready floor
  change (compact R).Runs _ _ (12*(a-high (s.heap.erase i))+1) _ at run
  exact ⟨u,(Routine.seq_runs (head R) go run).mono (by omega) (max_le le_rfl go.output_size),last⟩

end DCH.PointerMachine.Reserve
