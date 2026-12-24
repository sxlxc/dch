module

public import DCH.Unified.Bootstrap.Functor.PushHeader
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



variable {m n : Rows 12} {k i : ℕ} {rs : List (List (Slot j))} {bs xs : List ℕ}

theorem Levels.table (h : Levels m k (rs.drop k) bs) : BucketTable m rs k bs := by
  induction bs generalizing k with
  | nil => trivial
  | cons i bs ih =>
    simp only [Levels, List.head?_drop] at h
    refine ⟨h.1, h.2.1, ih ?_⟩
    rw [← List.drop_one (l := rs.drop k), List.drop_drop] at h
    exact h.2.2

theorem Levels.fit (h : Levels m k rs bs) : rs.length ≤ bs.length := by
  induction bs generalizing k rs with
  | nil => rw [show rs = [] from h]; exact le_rfl
  | cons i bs ih =>
    have le := ih h.2.2
    rw [List.length_tail] at le
    rw [List.length_cons]; omega

theorem Levels.copy (h : Levels m k rs bs) (slots : LinksKept m n rs.flatten)
    (same : ∀ i ∈ bs, ∀ row, m.lookup i = some row →
      ∃ r, n.lookup i = some r ∧ r 0 = row 0 ∧ r 1 = row 1) :
    Levels n k rs bs := by
  induction bs generalizing k rs with
  | nil => exact h
  | cons i bs ih =>
    obtain ⟨⟨row, rd, head, len⟩, links, tail⟩ := h
    obtain ⟨r, read, hx, hy⟩ := same i List.mem_cons_self _ rd
    rw [show rs.flatten = rs.head?.getD [] ++ rs.tail.flatten by cases rs <;> rfl] at slots
    exact ⟨⟨_, read, hx.trans head, hy.trans len⟩,
      move_bucket (fun _ hv => slots _ (List.mem_append_left _ hv)) links,
      ih tail (fun _ hv => slots _ (List.mem_append_right _ hv)) (fun _ hi => same _ (.tail _ hi))⟩

theorem Levels.prefix (h : Levels m (k + xs.length) rs bs)
    (blank : ∀ i ∈ xs, ∃ r, m.lookup i = some r ∧ r 0 = .nil ∧ r 1 = .scalar 0) :
    Levels m k (List.replicate xs.length [] ++ rs) (xs ++ bs) := by
  induction xs generalizing k with
  | nil => simpa
  | cons i xs ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append]
    obtain ⟨r, rd, h0, h1⟩ := blank _ List.mem_cons_self
    refine ⟨⟨_, rd, h0, ?_⟩, trivial, ih ?_ (fun _ hi => blank _ (.tail _ hi))⟩
    · simpa using h1
    · rw [show k + 1 + xs.length = k + (i :: xs).length by simp; omega]; exact h

theorem Levels.insert {v : Slot j} (h : Levels m xs.length rs (i :: bs))
    (slots : LinksKept m n rs.flatten)
    (blank : ∀ i ∈ xs, ∃ r, n.lookup i = some r ∧ r 0 = .nil ∧ r 1 = .scalar 0)
    (same : ∀ i ∈ bs, ∀ row, m.lookup i = some row →
      ∃ r, n.lookup i = some r ∧ r 0 = row 0 ∧ r 1 = row 1)
    (bucket : ∃ r, n.lookup i = some r ∧ r 0 = .ptr v.addr ∧
      r 1 = .scalar (((rs.head?.getD []).length + 1 : ℕ) : ℝ))
    (slot : ∃ r, n.lookup v.addr = some r ∧ r 6 = .scalar xs.length ∧
      r 8 = firstSlot (rs.head?.getD []) ∧ r 11 = firstSlot (rs.head?.getD [])) :
    Levels n 0 (publishRanks xs.length v rs) (xs ++ i :: bs) := by
  apply Levels.prefix _ blank
  rw [Nat.zero_add, List.drop_one]
  rw [show rs.flatten = rs.head?.getD [] ++ rs.tail.flatten by cases rs <;> rfl] at slots
  exact ⟨bucket, ⟨slot, move_bucket (fun _ hv => slots _ (List.mem_append_left _ hv)) h.2.1⟩,
    h.2.2.copy (fun _ hv => slots _ (List.mem_append_right _ hv)) same⟩

end DCH.Unified.Bootstrap.Functor
