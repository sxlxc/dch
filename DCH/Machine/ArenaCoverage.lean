module

public import DCH.Machine.ArenaSweep
import Mathlib.Tactic

/-! A local allocation list can share the heap with another allocator. An absent frame gives exact enumeration for whole-heap reclamation. -/
@[expose] public section
namespace DCH.PointerMachine.Arena

def covered (extra : Option (Finset ℕ)) (xs : Finset ℕ) :=
  match extra with
  | none => xs
  | some more => xs ∪ more

theorem covered_subset (extra : Option (Finset ℕ)) (xs : Finset ℕ) : xs⊆covered extra xs := by
  cases extra
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left

theorem covered_union (extra : Option (Finset ℕ)) (xs ys : Finset ℕ) :
    covered extra (xs ∪ ys)=xs ∪ covered extra ys := by
  cases extra <;> simp [covered,Finset.union_assoc]

theorem covered_insert (extra : Option (Finset ℕ)) (i : ℕ) (xs : Finset ℕ) :
    covered extra (insert i xs)=insert i (covered extra xs) := by
  cases extra <;> simp [covered]

end DCH.PointerMachine.Arena
