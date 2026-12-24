module

public import DCH.Hull.ChartEpochTicketArenaReclaim
import Mathlib.Tactic

/-! The physical sweep changes only the external frame of the successor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
open PointerMachine HeapFrame Protection
open scoped Classical

variable {R : ℕ} {s t : Host R} {frame : Rows 8} {k p : ℕ}


variable {base : Host R} {h : Rows 6}

theorem Listed.disjoint (old : Listed base frame) (dis : h.Disjoint (Arena.project base.heap)) :
    h.Disjoint (Arena.project frame) := by
  intro i hi mem
  have hf : i∈frame.keys := by simpa only [Arena.project_keys] using
    (show i∈(Arena.project frame (F:=6)).keys from mem)
  apply dis i hi
  change i∈(Arena.project base.heap (F:=6)).keys
  rw [Arena.project_keys]
  exact old.subset hf

theorem Reclaimed.reframe (out : Reclaimed base s t frame) (old : Listed base frame)
    (heap : (logical s).heap=h ∪ Arena.project base.heap)
    (dis : h.Disjoint (Arena.project base.heap)) :
    (logical t).heap=h ∪ Arena.project frame ∧ h.Disjoint (Arena.project frame) := by
  refine ⟨?_,old.disjoint dis⟩
  apply Finmap.ext_lookup
  intro i
  by_cases hit : i∈base.heap.keys
  · have off : i∉h := by
      intro hi
      apply dis i hi
      change i∈(Arena.project base.heap (F:=6)).keys
      rw [Arena.project_keys]
      exact hit
    rw [Finmap.lookup_union_right off]
    simp only [logical,Arena.project_lookup,out.inside i hit]
  · have miss : i∉frame.keys := fun h => hit (old.subset h)
    have hs : (logical t).heap.lookup i=(logical s).heap.lookup i := by
      simp only [logical,Arena.project_lookup,out.outside i hit]
    have away : i∉Arena.project base.heap (F:=6) := by
      change i∉(Arena.project base.heap (F:=6)).keys
      rw [Arena.project_keys]
      exact hit
    have off : i∉Arena.project frame (F:=6) := by
      change i∉(Arena.project frame (F:=6)).keys
      rw [Arena.project_keys]
      exact miss
    rw [hs,heap,Finmap.lookup_union_left_of_not_in away,Finmap.lookup_union_left_of_not_in off]

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
