module

public import DCH.Unified.Bootstrap.Functor.CutScan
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


open JoinDelete.Physical (Directory)
variable {d : Directory} {m n : Rows 12} {prev h last next : Word}
  {ps : List Point} {is : List ℕ} {p q : Point} {i k : ℕ} {row : Fin 12 → Word}


variable {hdr anchor cell : ℕ}

theorem read_put {j : ℕ} (rd : m.lookup i = some row) (f : Fin 12) (v : Word) :
    (putField m j f v).lookup i = some (if i = j then Function.update row f v else row) := by
  by_cases e : i = j
  · subst j; rw [ite_eq_left rfl]; exact putField_read rd _ _
  · rw [ite_eq_right e, putField_other e, rd]

structure RemovedRow (hdr anchor i : ℕ) (prev next : Word) (r w : Fin 12 → Word) : Prop where
  head : w 0 = if prev = .nil ∧ i = hdr then next else r 0
  forward : w 1 = if next = .nil ∧ i = hdr then prev else if prev = .ptr i then next else r 1
  back : w 2 = if next = .ptr i ∨ (next = .nil ∧ i = anchor) then prev else r 2
  upper : ∀ k : Fin 12, 3 ≤ k.val → w k = r k

theorem read_unlinked (rd : m.lookup i = some row) (ne : i ≠ cell)
    (left : neighbor m prev) (right : neighbor m next) :
    ∃ w, (unlinked m hdr anchor cell prev next).lookup i = some w ∧
      RemovedRow hdr anchor i prev next row w := by
  let b := updateNeighbor m hdr prev 0 1 next
  have step : ∃ r, b.lookup i = some r ∧
      r 0 = (if prev = .nil ∧ i = hdr then next else row 0) ∧
      r 1 = (if prev = .ptr i then next else row 1) ∧
      ∀ k : Fin 12, 2 ≤ k.val → r k = row k := by
    unfold b
    rcases left with rfl | ⟨k, _, rfl⟩
    · refine ⟨_, read_put rd _ _, ?_, ?_, ?_⟩
      · split <;> simp_all
      · split <;> simp
      · intro f hf; split <;> first | rfl | exact Function.update_of_ne (by omega) ..
    · refine ⟨_, read_put rd _ _, ?_, ?_, ?_⟩
      · split <;> simp
      · by_cases e : i = k <;> simp [e, Ne.symm]
      · intro f hf; split <;> first | rfl | exact Function.update_of_ne (by omega) ..
  obtain ⟨r, read, h0, h1, high⟩ := step
  rw [unlinked, Finmap.lookup_erase_ne ne]
  change ∃ w, (backRows b hdr anchor prev next).lookup i = some w ∧ _
  rcases right with rfl | ⟨k, _, rfl⟩
  · simp only [backRows, updateNeighbor, ite_true]
    refine ⟨_, read_put (read_put read _ _) _ _, ?_, ?_, ?_, ?_⟩
    · rw [← h0]; split_ifs <;> rfl
    · by_cases e : i = hdr <;> simp [e] <;> split <;> simp [h1]
    · split_ifs <;> simp_all
    · intro f hf
      split_ifs <;> simp only [Function.update_of_ne (by omega : f ≠ 2),
        Function.update_of_ne (by omega : f ≠ 1), high f (by omega)]
  · simp only [backRows, updateNeighbor, reduceCtorEq, ite_false]
    refine ⟨_, read_put read _ _, ?_, ?_, ?_, ?_⟩
    · split <;> simpa using h0
    · split <;> simpa using h1
    · by_cases e : i = k <;> simp [e, high 2 (by decide), eq_comm]
    · intro f hf
      split <;> simp [show f ≠ 2 by omega, high f (by omega)]

end DCH.Unified.Bootstrap.Functor
