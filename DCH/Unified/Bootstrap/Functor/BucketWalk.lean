module

public import DCH.Unified.Bootstrap.Functor.EpochState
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


variable {m : Rows 12} {rs : List (List (Slot j))} {k i last : ℕ} {bs tail : List ℕ}

def Levels (m : Rows 12) : ℕ → List (List (Slot j)) → List ℕ → Prop
  | _, rs, [] => rs = []
  | k, rs, i :: bs =>
    let vs := rs.head?.getD []
    (∃ r, m.lookup i = some r ∧ r 0 = firstSlot vs ∧ r 1 = .scalar vs.length) ∧
    BucketLinks m k vs ∧ Levels m (k+1) rs.tail bs

theorem levels_drop (table : BucketTable m rs k bs) (fit : rs.length ≤ k + bs.length) :
    Levels m k (rs.drop k) bs := by
  induction bs generalizing k with
  | nil => simpa [Levels] using List.drop_eq_nil_of_le (show rs.length ≤ k by simpa using fit)
  | cons i bs ih =>
    simp only [Levels, List.head?_drop]
    refine ⟨table.1, table.2.1, ?_⟩
    rw [← List.drop_one, List.drop_drop]
    exact ih table.2.2 (by simp only [List.length_cons] at fit; omega)

theorem levels_zero (table : BucketTable m rs 0 bs) (fit : rs.length ≤ bs.length) :
    Levels m 0 rs bs := by simpa using levels_drop table (by simpa using fit)

theorem bucket_suffix (h : Levels m k rs (i :: bs))
    (path : Arena.SpineAt 2 m ((i :: bs) ++ tail)) (nd : (i :: bs).Nodup)
    (end_ : (i :: bs).getLast (by simp) = last) :
    ∃ n, Suffix m last i (firstSlot rs.flatten) n ∧ n ≤ (i :: bs).length := by
  induction bs generalizing k i rs with
  | nil =>
    obtain ⟨⟨r, rd, link, _⟩, _, rest⟩ := h
    have eq : rs.tail = [] := rest
    have single : rs.flatten = rs.head?.getD [] := by
      cases rs with
      | nil => rfl
      | cons v vs => change vs = [] at eq; simp [eq]
    rw [single]
    refine ⟨1, ?_, le_rfl⟩
    change i = last at end_
    subst last
    generalize eqv : rs.head?.getD [] = vs at link ⊢
    cases vs with
    | nil => exact .exhausted rd link
    | cons v vs => exact .found rd link
  | cons a bs ih =>
    obtain ⟨⟨r, rd, link, _⟩, _, rest⟩ := h
    obtain ⟨⟨w, read, next⟩, spine⟩ := path
    obtain rfl := Option.some.inj (read.symm.trans rd)
    have lastEq : (a :: bs).getLast (by simp) = last := end_
    have ne : i ≠ last := fun e => (List.nodup_cons.mp nd).1
      (by rw [e, ← lastEq]; exact List.getLast_mem _)
    have split : rs.flatten = rs.head?.getD [] ++ rs.tail.flatten := by cases rs <;> rfl
    rw [split]
    generalize eq : rs.head?.getD [] = vs at link ⊢
    cases vs with
    | nil =>
      obtain ⟨n, walk, short⟩ := ih rest spine (List.nodup_cons.mp nd).2 lastEq
      exact ⟨n+1, .skip read link ne next walk, Nat.succ_le_succ short⟩
    | cons v vs => exact ⟨1, .found read link, Nat.succ_le_succ (Nat.zero_le _)⟩

end DCH.Unified.Bootstrap.Functor
