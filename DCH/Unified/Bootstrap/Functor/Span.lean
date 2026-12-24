module

public import DCH.Unified.Bootstrap.Functor.AddMarks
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


variable {m m' : Rows 12} {xs ys : List ℕ} {w v : Word} {i : ℕ}

def Span (m : Rows 12) (w : Word) : List ℕ → Prop
  | [] => True
  | i :: is => (∃ row, m.lookup i = some row ∧ row 2 = Arena.front is w) ∧ Span m w is

theorem span_nil : Span m .nil xs ↔ Arena.SpineAt 2 m xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons i xs ih => rw [Span, Arena.SpineAt, ih]

theorem span_append : Span m w (xs ++ ys) ↔ Span m (Arena.front ys w) xs ∧ Span m w ys := by
  induction xs with
  | nil => simp [Span]
  | cons i xs ih => rw [List.cons_append, Span, Span, Arena.front_append, ih, and_assoc]

theorem Span.mem (h : Span m w xs) (hi : i ∈ xs) : i ∈ m := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp hi with rfl | tail
    · obtain ⟨_, rd, _⟩ := h.1
      exact Finmap.mem_of_lookup_eq_some rd
    · exact ih h.2 tail

theorem Span.move (h : Span m w xs) (keep : ∀ i ∈ xs, ∀ row, m.lookup i = some row →
    ∃ r, m'.lookup i = some r ∧ r 2 = row 2) : Span m' w xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨r, rd, next⟩ := h.1
    obtain ⟨s, read, same⟩ := keep i List.mem_cons_self r rd
    exact ⟨⟨s, read, same.trans next⟩, ih h.2 (fun j hj => keep j (.tail _ hj))⟩

theorem Span.patch (h : Span m w xs) (nd : xs.Nodup)
    (end_ : Arena.front xs.reverse .nil = .ptr i)
    (keep : ∀ k ∈ xs, ∀ row, m.lookup k = some row →
      ∃ r, m'.lookup k = some r ∧ r 2 = if k = i then v else row 2) : Span m' v xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨r, rd, next⟩ := h.1
    obtain ⟨y, read, eq⟩ := keep a List.mem_cons_self _ rd
    cases xs with
    | nil =>
      obtain rfl := Word.ptr.inj end_
      exact ⟨⟨_, read, eq.trans (ite_eq_left rfl)⟩, trivial⟩
    | cons z zs =>
      have tail : Arena.front (z :: zs).reverse .nil = .ptr i := by
        rw [List.reverse_cons, Arena.front_append] at end_
        generalize e : (z :: zs).reverse = ls at end_ ⊢
        cases ls with
        | nil => simp at e
        | cons => exact end_
      have mem := List.mem_reverse.mp (Arena.front_mem tail.symm)
      have ne : a ≠ i := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ mem)
      exact ⟨⟨_, read, eq.trans ((ite_eq_right ne).trans next)⟩,
        ih h.2 (List.nodup_cons.mp nd).2 tail (fun k hk => keep _ (.tail _ hk))⟩

theorem ScanChain.reverse {d : JoinDelete.Physical.Directory} {prev first last : Word}
    {ps : List Point} (h : ScanChain d m prev first last ps xs) :
    Span m prev xs.reverse := by
  induction h with
  | nil => trivial
  | @cons _ i _ _ _ _ _ rd _ back _ ih =>
    rw [List.reverse_cons, span_append]
    exact ⟨ih, ⟨_, rd, back⟩, trivial⟩

end DCH.Unified.Bootstrap.Functor
