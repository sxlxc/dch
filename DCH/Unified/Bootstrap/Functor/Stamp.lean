module

public import DCH.Unified.Bootstrap.Functor.Snapshot
import Mathlib.Tactic

/-! Reload counts surviving points. The public history counts every
insertion, so restore it from the old doubling threshold after reload. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Merger.Physical.BridgeCode (Atom)
open Reload (cursor)

def stamp (R : ℕ) : Atom (R + 8) 12 := .write (cursor R 6) 4 (cursor R 5)

theorem stamp_runs {R : ℕ} (s : PointerMachine.Store (R + 8) 12) {old frame : Rows 12}
    {r a n : ℕ} (h : After J S cp r a old frame u amount s.heap)
    (addr : s.reg (cursor R 6) = .ptr a) (value : s.reg (cursor R 5) = .scalar n) :
    ∃ t b, (stamp R).code.Runs s t 1 s.size ∧ t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Active J S cp u n amount t.heap r a b ∧ Preserved a old b := by
  obtain ⟨owned, heap, dis, active, keep⟩ := h
  have link := active.node heap
  have mem := active.mem
  obtain ⟨_, data, row, miss, split, out, _, spare, body⟩ := active
  have read : s.heap.lookup a = some row := by
    rw [heap, Finmap.lookup_union_left (Finmap.mem_keys.mp mem), split, Finmap.lookup_insert]
  let v := Function.update row 4 (.scalar n)
  let b := owned.insert a v
  let t := PointerMachine.Store.mk s.reg (s.heap.insert a v)
  have ev : (stamp R).exec s = some t := by
    simp [stamp, Atom.exec, addr, value, read, t, v]
  have free := dis a (Finmap.mem_keys.mp mem)
  have df : b.Disjoint frame := rows_disjoint_insert_left dis free
  have final : t.heap = b ∪ frame := by
    change s.heap.insert a v = _
    rw [heap, rows_insert_union free]
  have eq : b = data.insert a v := by unfold b; rw [split, Finmap.insert_insert]
  refine ⟨t, b, (Atom.sound ev).1, final, df, ?_, keep.trans ?_ mem⟩
  · rw [final]
    refine ⟨Attached.append_left link df, data, v, miss, eq, ?_, by simp [v], ?_, ?_⟩
    · rwa [eq, PolyNavAlloc.rows_keys_insert, ← PolyNavAlloc.rows_keys_insert,
        ← split]
    · simpa [Spare, v] using spare
    · simpa [v] using body
  · intro w w' rw rw'
    rw [split, Finmap.lookup_insert] at rw
    rw [eq, Finmap.lookup_insert] at rw'
    obtain rfl := Option.some.inj rw
    obtain rfl := Option.some.inj rw'
    simp [v]

end DCH.Unified.Bootstrap.Functor
