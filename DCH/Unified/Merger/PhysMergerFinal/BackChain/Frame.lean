module
public import DCH.Unified.Merger.DisjointCoreBack.Stages
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCoreBack
open TieBookWrapper (Heap Split)
open scoped Classical

/-- Lookup agreement on the addresses the consumer reads. -/
def Agrees (h g : Heap) (xs : Finset ℕ) : Prop :=
  ∀ i ∈ xs, g.lookup i = h.lookup i

namespace Agrees
variable {h g : Heap} {xs ys : Finset ℕ}

theorem mono (a : Agrees h g ys) (sub : xs ⊆ ys) : Agrees h g xs :=
  fun i m => a i (sub m)

theorem ofSplits {b f f' : Heap} (a : Split h b f) (c : Split g b f')
    (sub : xs ⊆ b.keys) : Agrees h g xs := by
  intro i m
  have mem := Finmap.mem_keys.mp (sub m)
  rw [a.eq, c.eq, Finmap.lookup_union_left mem, Finmap.lookup_union_left mem]

theorem mem (a : Agrees h g xs) {i : ℕ} (hi : i ∈ xs) (m : i ∈ h) : i ∈ g := by
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
  exact Finmap.mem_of_lookup_eq_some ((a i hi).trans lk)

theorem live (a : Agrees h g xs) {o : Option ℕ} (sub : o.toList.toFinset ⊆ xs)
    (l : Live h o) : Live g o := by
  intro i e
  exact Finmap.mem_keys.mpr (a.mem (sub (by simp [e])) (Finmap.mem_keys.mp (l i e)))

theorem update (a : Agrees h g xs) (o : Option ℕ) (j : Fin 10) (w : Word) :
    Agrees (updField h o j w) (updField g o j w) xs := by
  intro i hi
  by_cases e : o = some i
  · subst o
    have lk := a i hi
    cases r : h.lookup i <;> simp [updField,lk,r]
  · rw [updField_lookup_ne _ _ e, updField_lookup_ne _ _ e, a _ hi]

theorem read (a : Agrees h g xs) {i : ℕ} (hi : i ∈ xs) {j : Fin 10} {w : Word}
    (p : DisjointCoreCreate.Incident.Read h i j w) : DisjointCoreCreate.Incident.Read g i j w := by
  obtain ⟨r,lk,e⟩ := p
  exact ⟨r,(a i hi).trans lk,e⟩

end Agrees

/-- Isolate any subheap whose rows are present verbatim in the larger heap. -/
theorem split_of_sub {a h : Heap} (sub : SymbolicCreate.HeapSub a h) :
    Split h a (Arena.clearedRows h a.keys.toList) := by
  constructor
  · apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ a
    · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
      rw [Finmap.lookup_union_left m, sub _ _ lk, lk]
    · rw [Finmap.lookup_union_right m, Arena.clearedRows_lookup]
      simp [Finmap.mem_keys, m]
  · intro i mi mj
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp mj
    simp [Arena.clearedRows_lookup, Finmap.mem_keys, mi] at lk

end DCH.Unified.Merger.PhysMergerFinal.BackChain
