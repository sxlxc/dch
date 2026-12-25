module

public import DCH.Opaque.Contents
public import DCH.Opaque.ListRep
import Mathlib.Tactic

/-! Live slots and slots with outstanding references form two ordered lists.
A slot's reference count includes one reference while the slot is live. -/
@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame
variable {R F : Type}

structure Book (L S : Finset ℕ) (c : ℕ → ℕ) (e : Names) (p : Phys R F) : Prop where
  keys : p.heap.keys = S.image e
  all : Links false S e p
  live : Links true L e p
  id : ∀ i ∈ S, get p (e i) (.meta 4) = .scalar i
  count : ∀ i ∈ S, get p (e i) (.meta 5) = .scalar (c i)

structure Rep [Fintype R] [Fintype F] (s : Mem R F) (e : Names) (p : Phys R F) : Prop where
  book : Book s.heap.keys (support s) (refs s) e p
  contents : Contents s (support s) e p

variable {p q : Phys R F} {s : Mem R F} {L S : Finset ℕ} {e : Names} {c : ℕ → ℕ}

theorem Book.heap (h : Book L S c e p) : InHeap S e p := by
  intro i hi
  rw [h.keys]
  exact Finset.mem_image_of_mem _ hi

theorem live_sub [Fintype R] [Fintype F] (s : Mem R F) : s.heap.keys ⊆ support s :=
  fun _ h => mem_support.mpr (live_refs h)

theorem Contents.unchanged {b} (h : Contents s S e p) (u : Unchanged b p q) :
    Contents s S e q := by
  apply h.keep (Finset.Subset.refl _)
  all_goals intros; first | apply u.regs | apply u.fields
  all_goals simp

theorem Book.keep (h : Book L S c e p) (keys : q.heap.keys = p.heap.keys)
    (reg : ∀ i : Scratch, i.val < 4 → q.reg (.tmp i) = p.reg (.tmp i))
    (fields : ∀ a i, get q a (.meta i) = get p a (.meta i)) : Book L S c e q :=
  ⟨keys.trans h.keys,
   h.all.congr (fun _ _ => rfl) (reg _ (by decide)) (reg _ (by decide))
     (fun _ _ => fields _ _) (fun _ _ => fields _ _),
   h.live.congr (fun _ _ => rfl) (reg _ (by decide)) (reg _ (by decide))
     (fun _ _ => fields _ _) (fun _ _ => fields _ _),
   fun i hi => (fields _ _).trans (h.id i hi),
   fun i hi => (fields _ _).trans (h.count i hi)⟩

theorem Book.bump [DecidableEq F] (h : Book L S c e p) {a : ℕ} (mem : a ∈ S)
    (d : ℕ → ℕ) (eq : ∀ i, i ≠ a → d i = c i) :
    Book L S d e (edit p (e a) (.meta 5) (.scalar (d a))) := by
  refine ⟨edit_keys (h.heap a mem) _ _ |>.trans h.keys,
    h.all.congr (fun _ _ => rfl) rfl rfl ?_ ?_,
    h.live.congr (fun _ _ => rfl) rfl rfl ?_ ?_, ?_, ?_⟩
  · intros; simp [prev]
  · intros; simp [next]
  · intros; simp [prev]
  · intros; simp [next]
  · intro i hi; simp [h.id i hi]
  · intro i hi
    by_cases he : i = a
    · subst i; simp
    · simp [he, eq i he, h.count i hi]

theorem Contents.bump [DecidableEq F] (h : Contents s S e p) (a v) :
    Contents s S e (edit p a (.meta 5) v) := by
  apply h.keep (q:=edit p a (.meta 5) v) (Finset.Subset.refl _) (fun _ => rfl) (fun _ => rfl) <;> intros <;> simp

theorem Book.tmp [DecidableEq R] (h : Book L S c e p) {i : Scratch} (hi : 4 ≤ i.val) (v) :
    Book L S c e (p.put (.tmp i) v) := by
  apply h.keep (q:=p.put (.tmp i) v) rfl _ (fun _ _ => rfl)
  intro j hj
  exact Function.update_of_ne (fun h => by cases h; omega) ..

theorem Contents.tmp [DecidableEq R] (h : Contents s S e p) (i v) :
    Contents s S e (p.put (.tmp i) v) := by
  apply h.keep (q:=p.put (.tmp i) v) (Finset.Subset.refl _) _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) <;>
    intro d <;> simp [Mem.put]

theorem Rep.tmp [Fintype R] [Fintype F] [DecidableEq R] (h : Rep s e p)
    {i : Scratch} (hi : 4 ≤ i.val) (v) : Rep s e (p.put (.tmp i) v) :=
  ⟨h.book.tmp hi v, h.contents.tmp i v⟩

end DCH.Opaque
