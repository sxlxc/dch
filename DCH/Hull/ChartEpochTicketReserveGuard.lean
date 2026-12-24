module

public import DCH.Hull.ChartEpochTicketReserveSealed
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open Protection HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

variable {D : Finset ℕ}
theorem entry_guard (ok : Sealed D t) :
    Guard (insert (high t.heap) D) (entryState t) := by
  let z := high t.heap
  have fresh : z∉t.heap.keys := missing le_rfl
  have avoid {w : Word} (valid : Inside (t.heap.keys \ D) w) :
      Avoid (insert z D) w := by
    intro i hit eq
    obtain ⟨low,off⟩ := Finset.mem_sdiff.mp (valid i eq)
    exact (Finset.mem_insert.mp hit).elim (fun e => fresh (e ▸ low)) off
  refine ⟨?_,fun i => avoid (ok.ports _),?_⟩
  · intro i hi
    change i∈(project t.heap).insert z (fun _ => Word.nil)
    refine Finmap.mem_insert.mpr ((Finset.mem_insert.mp hi).imp id ?_)
    intro hit
    change i∈(project t.heap (F:=6)).keys
    rw [project_keys]
    exact ok.valid hit
  intro i r miss rd
  obtain ⟨ne,off⟩ := not_or.mp (mt Finset.mem_insert.mpr miss)
  simp only [entryState,Finmap.lookup_insert_of_ne _ ne,project_lookup] at rd
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
  exact fun i => avoid (ok.rows off hit (Fin.castAdd 2 i))

end DCH.PointerMachine.Reserve
