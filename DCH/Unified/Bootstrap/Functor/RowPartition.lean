module

public import DCH.Unified.Bootstrap.Functor.Reservation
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

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

open PrimaryRBTree

variable {m : Rows 12} {A B C : Finset ℕ} {i : ℕ} {r : Fin 12 → Word}

structure RowPart (m h : Rows 12) (keys : Finset ℕ) : Prop where
  footprint : h.keys = keys
  same : ∀ i ∈ keys, h.lookup i = m.lookup i

theorem row_partition (keys : m.keys = A ∪ B) (apart : Disjoint A B) :
    ∃ a b, m = a ∪ b ∧ a.Disjoint b ∧ RowPart m a A ∧ RowPart m b B := by
  let b := restrictRows m B
  have footprint : b.keys = B := by
    rw [show b = _ from rfl, restrictRows_keys, keys, Finset.inter_eq_right.mpr Finset.subset_union_right]
  obtain ⟨eq, sep, card⟩ := restrictRows_partition (h := m) (rest := b) (S := A)
    (by rw [keys]; exact Finset.subset_union_left) (by rw [footprint]; exact apart) (by
      intro i miss
      rw [show b = _ from rfl, restrictRows_lookup]
      split
      · rfl
      · exact Finmap.lookup_eq_none.mpr (fun h => by
          have mem := Finmap.mem_keys.mpr h
          rw [keys, Finset.mem_union] at mem
          tauto))
  exact ⟨_, _, eq, sep, ⟨card, fun i hi => by simp [hi]⟩, ⟨footprint, fun i hi => by simp [b, hi]⟩⟩

structure ThreeParts (m a b c : Rows 12) (A B C : Finset ℕ) : Prop where
  heap : m = a ∪ (b ∪ c)
  left : a.Disjoint (b ∪ c)
  right : b.Disjoint c
  first : RowPart m a A
  second : RowPart m b B
  third : RowPart m c C

theorem split_three (keys : m.keys = A ∪ (B ∪ C))
    (first : Disjoint A (B ∪ C)) (second : Disjoint B C) :
    ∃ a b c, ThreeParts m a b c A B C := by
  obtain ⟨a, z, eq, sep, left, rest⟩ := row_partition keys first
  obtain ⟨b, c, split, apart, mid, right⟩ := row_partition rest.footprint second
  rw [split] at eq sep
  exact ⟨a, b, c, eq, sep, apart, left,
    ⟨mid.footprint, fun i hi => (mid.same i hi).trans (rest.same i (Finset.mem_union_left _ hi))⟩,
    ⟨right.footprint, fun i hi => (right.same i hi).trans (rest.same i (Finset.mem_union_right _ hi))⟩⟩

variable {h₁ h₂ h₃ : Rows 12}

theorem ThreeParts.dropFirst (h : ThreeParts m h₁ h₂ h₃ A B C) (mem : i ∈ C) :
    let m' := h₂ ∪ h₃.insert i r
    m'.keys = B ∪ C ∧ m'.lookup i = some r ∧
      (∀ j ∈ B ∪ C, j ≠ i → m'.lookup j = m.lookup j) ∧
      ∀ f, m.Disjoint f → m'.Disjoint f := by
  have in3 : i ∈ h₃ := Finmap.mem_keys.mp (h.third.footprint.symm ▸ mem)
  have out2 : i ∉ h₂ := fun y => h.right i y in3
  have keys : (h₂ ∪ h₃.insert i r).keys = B ∪ C := by
    rw [Finmap.keys_union, h.second.footprint, PolyNavAlloc.rows_keys_insert,
      h.third.footprint, Finset.insert_eq_of_mem mem]
  refine ⟨keys, by rw [Finmap.lookup_union_right out2, Finmap.lookup_insert], ?_, ?_⟩
  · intro j hj ne
    by_cases hb : j ∈ h₂
    · rw [Finmap.lookup_union_left hb, h.second.same j (h.second.footprint ▸ Finmap.mem_keys.mpr hb)]
    · have out : j ∉ B := fun x => hb (Finmap.mem_keys.mp (h.second.footprint.symm ▸ x))
      rw [Finmap.lookup_union_right hb, Finmap.lookup_insert_of_ne _ ne,
        h.third.same j ((Finset.mem_union.mp hj).resolve_left out)]
  · intro f sep
    rw [rows_disjoint_iff_keys, keys]
    rw [rows_disjoint_iff_keys, h.heap, Finmap.keys_union, Finmap.keys_union,
      h.second.footprint, h.third.footprint] at sep
    exact Disjoint.mono_left Finset.subset_union_right sep

end DCH.Unified.Bootstrap.Functor
