module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ExactOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Emit
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

private theorem push_keys (e : Event) (xs : List Event) (i : Word) :
    i ∈ (push e xs).map key ↔ i = key e ∨ i ∈ xs.map key := by
  cases xs with
  | nil => simp [push,cons,key,relink]
  | cons a xs =>
    by_cases eq : e.row 2 = a.row 2
    · simp [push,cons,key,relink,eq]
    simp [push,cons,key,relink,eq]

theorem collect_keys (xs ys : List Event) (i : Word) :
    i ∈ (collect xs ys).map key ↔ i ∈ xs.map key ∨ i ∈ ys.map key := by
  induction xs generalizing ys with
  | nil => simp [collect]
  | cons e xs ih =>
    rw [collect,ih,push_keys,List.map_cons,List.mem_cons]
    tauto

theorem stream_dividers {h phy : Heap} {pool es xs} (src : LocalSearch.Stream h phy pool es xs)
    (i : ℕ) : i ∈ dividers xs ↔ Word.ptr i ∈ xs.map key := by
  constructor
  · intro mem
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨e,m,(stream_keys src e m).1⟩
  intro mem
  obtain ⟨e,m,eq⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨e,m,Word.ptr.inj ((stream_keys src e m).1.symm.trans eq)⟩

/-- A duplicate ticket is released, and every allocated divider is still
referenced by a surviving back-search ticket. -/
theorem collect_dividers {h g phy : Heap} {pool es xs}
    (src : LocalSearch.Stream h phy pool es xs)
    (dst : LocalSearch.Stream g phy pool es (collect xs [])) (i : ℕ) :
    i ∈ dividers (collect xs []) ↔ i ∈ dividers xs := by
  rw [stream_dividers dst,stream_dividers src,collect_keys]
  simp

end DCH.Unified.Merger.DisjointCoreTwoPhase.Emit
