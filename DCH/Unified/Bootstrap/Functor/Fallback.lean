module

public import DCH.Unified.Bootstrap.Functor.LineStep
import Mathlib.Tactic

/-! The navigation routines need a point outside their mutable heap.
The three cursor registers are free until the first journal cell. -/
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


open Merger.Physical.BridgeCode (Script Atom ops)
variable {i : ℕ} {r : RecordKeys.Row}

def readPoint (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.read (port S 5) 0 (port S 1), .read (port S 5) 1 (port S 2),
    .read (port S 5) 3 (port S 3)]

def writePoint (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.write (port S 5) 0 (port S 1), .write (port S 5) 1 (port S 2),
    .write (port S 5) 3 (port S 3)]

def fallback (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) ((readPoint S).code (port S 8))
    (.seq (port S 8) (Barrier.allocReg (port S 5)) ((writePoint S).code (port S 8)))

def fallbackRow (r : RecordKeys.Row) : Fin 12 → Word :=
  Function.update (Function.update (Function.update (fun _ => .nil)
    0 (.scalar r.point.1)) 1 (.scalar r.point.2)) 3 (.scalar r.exponent)

theorem fallback_runs (s : RunStore S) (point : PointAt12 s.heap i r) (ptr : s.reg (port S 5) = .ptr i) :
    ∃ t g, (fallback S).Runs s t 15 (s.size + 1) ∧ g ∉ s.heap ∧
      t.heap = s.heap.insert g (fallbackRow r) ∧ t.reg (port S 5) = .ptr g ∧
      ∀ k : Fin 10, k = 0 ∨ k = 4 ∨ 6 ≤ k.val → t.reg (port S k) = s.reg (port S k) := by
  obtain ⟨row, rd, x, y, e⟩ := point
  have diff {a b : Fin 10} (ne : a ≠ b) : port S a ≠ port S b := by simp [PolyNav.port, ne]
  let g := s.heap.keys.sup Nat.succ
  let v := ((s.put (port S 1) (.scalar r.point.1)).put (port S 2) (.scalar r.point.2)).put
    (port S 3) (.scalar r.exponent)
  let z : RunStore S := ⟨Function.update v.reg (port S 5) (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  let t : RunStore S := ⟨z.reg, s.heap.insert g (fallbackRow r)⟩
  have a : (readPoint S).exec s = some v := by
    unfold PolyNav.port at ptr
    simp [PolyNav.port, readPoint, ops, Script.exec, Atom.exec, Store.put, v, ptr, rd, x, y, e]
  have b : (writePoint S).exec z = some t := by
    simp [PolyNav.port, writePoint, ops, Script.exec, Atom.exec, Store.put, z, t, v, Finmap.insert_insert, fallbackRow]
  have fresh : g ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have alloc : (Barrier.allocReg (port S 5)).Runs v z 1 (s.size + 1) :=
    Barrier.allocReg_runs v _
  have go := Routine.seq_runs (port S 8) ((readPoint S).sound (port S 8) a).1
    (Routine.seq_runs (port S 8) alloc ((writePoint S).sound (port S 8) b).1)
  refine ⟨t, g, go.mono le_rfl (max_le (Nat.le_add_right ..) (max_le le_rfl alloc.output_size)),
    fun m => fresh (Finmap.mem_keys.mpr m), rfl, Function.update_self .., ?_⟩
  intro k hk
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  have h5 : k ≠ 5 := by omega
  simp [t, z, v, Store.put, diff h1, diff h2, diff h3, diff h5]

theorem fallback_point (rest : Rows 12) (g : ℕ) (r : RecordKeys.Row) :
    PointAt12 (rest.insert g (fallbackRow r)) g r :=
  ⟨_, Finmap.lookup_insert _, by simp [fallbackRow]⟩

end DCH.Unified.Bootstrap.Functor
