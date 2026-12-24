module

public import DCH.Unified.Bootstrap.Functor.RunReady
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


variable {a b pool tail : Rows 12} {g : ℕ} {row : Fin 12 → Word}

theorem append_row (fresh : g ∉ a) (w : Fin 12 → Word) (b : Rows 12) :
    (a ∪ b).insert g w = a ∪ b.insert g w := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = g
  · subst i; rw [Finmap.lookup_union_right fresh, Finmap.lookup_insert, Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ eq]
  by_cases mem : i ∈ a
  · rw [Finmap.lookup_union_left mem, Finmap.lookup_union_left mem]
  · rw [Finmap.lookup_union_right mem, Finmap.lookup_union_right mem, Finmap.lookup_insert_of_ne _ eq]

theorem append_scratch (sep : a.Disjoint (pool ∪ tail)) (apart : pool.Disjoint tail)
    (fresh : g ∉ a ∪ (pool ∪ tail)) (w : Fin 12 → Word) :
    (a ∪ (pool ∪ tail)).insert g w = a ∪ (pool ∪ tail.insert g w) ∧
    a.Disjoint (pool ∪ tail.insert g w) ∧ pool.Disjoint (tail.insert g w) ∧
    g ∉ tail ∧ (pool ∪ tail.insert g w).keys.card = pool.keys.card + tail.keys.card + 1 := by
  simp only [Finmap.mem_union, not_or] at fresh
  have a' := rows_disjoint_comm (rows_disjoint_insert_left (row := w) (rows_disjoint_comm sep) fresh.1)
  have p' := rows_disjoint_comm (rows_disjoint_insert_left (row := w) (rows_disjoint_comm apart) fresh.2.1)
  rw [append_row fresh.2.1] at a'
  refine ⟨by rw [append_row fresh.1, append_row fresh.2.1], a', p', fresh.2.2, ?_⟩
  rw [rows_union_card p', PolyNavAlloc.rows_keys_insert, Finset.card_insert_of_notMem
    (fun mem => fresh.2.2 (Finmap.mem_keys.mp mem)), Nat.add_assoc]

theorem scratch_release (s : RunStore S) (heap : s.heap = a ∪ tail.insert g row)
    (sep : a.Disjoint (tail.insert g row)) (ptr : s.reg (port S 5) = .ptr g) (fresh : g ∉ tail) :
    ∃ t, (Barrier.freeReg (port S 5)).Runs s t 1 s.size ∧ t.heap = a ∪ tail ∧
      a.Disjoint tail ∧ t.reg = s.reg := by
  have mem : g ∈ tail.insert g row := Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert _)
  have free := Barrier.freeReg_runs s (port S 5) ptr (by rw [heap]; exact Finmap.mem_union.mpr (.inr mem))
  refine ⟨_, free, ?_, ?_, rfl⟩
  · change s.heap.erase g = _
    rw [heap, ← append_row (fun h => sep g h mem)]
    apply Finmap.ext_lookup
    intro i
    by_cases eq : i = g
    · subst i
      rw [Finmap.lookup_erase, Finmap.lookup_union_right (fun h => sep g h mem), Finmap.lookup_eq_none.mpr fresh]
    · rw [Finmap.lookup_erase_ne eq, Finmap.lookup_insert_of_ne _ eq]
  · exact fun i h hit => sep i h (Finmap.mem_insert.mpr (.inr hit))

end DCH.Unified.Bootstrap.Functor
