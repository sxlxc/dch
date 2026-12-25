module

public import DCH.Machine
public import Mathlib.Data.Finset.Max

/-! Ordered lists of virtual identifiers. The missing endpoint represents
the position just before the first element or just after the last. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine

namespace Neighbors

def Inside (S : Finset ℕ) (i : Option ℕ) : Prop := ∀ a, i = some a → a ∈ S

def Before (i j : Option ℕ) : Prop := ∀ a b, i = some a → j = some b → a < b

instance (i j : Option ℕ) : Decidable (Before i j) := Classical.propDecidable _

def left (S : Finset ℕ) (j : Option ℕ) : Option ℕ :=
  let T := S.filter (fun a => Before (some a) j)
  if h : T.Nonempty then some (T.max' h) else none

def right (S : Finset ℕ) (i : Option ℕ) : Option ℕ :=
  let T := S.filter (fun b => Before i (some b))
  if h : T.Nonempty then some (T.min' h) else none

variable {S L : Finset ℕ} {i j k : Option ℕ} {a : ℕ}

@[simp] theorem inside_some : Inside S (some a) ↔ a ∈ S := by simp [Inside]
@[simp] theorem inside_none : Inside S none := by simp [Inside]
@[simp] theorem before_some {b : ℕ} : Before (some a) (some b) ↔ a < b := by simp [Before]
@[simp] theorem before_none_left : Before none j := by simp [Before]
@[simp] theorem before_none_right : Before i none := by simp [Before]

def Gap (S : Finset ℕ) (i j : Option ℕ) : Prop :=
  Before i j ∧ ∀ a ∈ S, Before i (some a) → Before (some a) j → False

theorem left_spec (S : Finset ℕ) (j : Option ℕ) : Inside S (left S j) ∧ Gap S (left S j) j := by
  unfold left
  dsimp only
  split
  · next h =>
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp (Finset.max'_mem _ h)
      exact ⟨inside_some.mpr mem,lt,fun a ha h₁ h₂ =>
        (not_lt.mpr (Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha,h₂⟩))) (before_some.mp h₁)⟩
  · next h => exact ⟨inside_none,before_none_left,fun a ha _ h₂ =>
      h ⟨a, Finset.mem_filter.mpr ⟨ha,h₂⟩⟩⟩

theorem right_spec (S : Finset ℕ) (i : Option ℕ) : Inside S (right S i) ∧ Gap S i (right S i) := by
  unfold right
  dsimp only
  split
  · next h =>
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
      exact ⟨inside_some.mpr mem,lt,fun a ha h₁ h₂ =>
        (not_lt.mpr (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha,h₁⟩))) (before_some.mp h₂)⟩
  · next h => exact ⟨inside_none,before_none_right,fun a ha h₁ _ =>
      h ⟨a, Finset.mem_filter.mpr ⟨ha,h₁⟩⟩⟩

theorem Gap.left_unique (g : Gap S i j) (h : Gap S k j) (hi : Inside S i) (hk : Inside S k) :
    i = k := by
  cases i <;> cases k
  · rfl
  · exact (g.2 _ (hk _ rfl) before_none_left h.1).elim
  · exact (h.2 _ (hi _ rfl) before_none_left g.1).elim
  · exact congrArg some (le_antisymm
      (not_lt.mp fun lt => h.2 _ (hi _ rfl) (before_some.mpr lt) g.1)
      (not_lt.mp fun lt => g.2 _ (hk _ rfl) (before_some.mpr lt) h.1))

theorem Gap.right_unique (g : Gap S i j) (h : Gap S i k) (hj : Inside S j) (hk : Inside S k) :
    j = k := by
  cases j <;> cases k
  · rfl
  · exact (g.2 _ (hk _ rfl) h.1 before_none_right).elim
  · exact (h.2 _ (hj _ rfl) g.1 before_none_right).elim
  · exact congrArg some (le_antisymm
      (not_lt.mp fun lt => g.2 _ (hk _ rfl) h.1 (before_some.mpr lt))
      (not_lt.mp fun lt => h.2 _ (hj _ rfl) g.1 (before_some.mpr lt)))

theorem Gap.left_eq (g : Gap S i j) (hi : Inside S i) : left S j = i :=
  (left_spec _ _).2.left_unique g (left_spec _ _).1 hi

theorem Gap.right_eq (g : Gap S i j) (hj : Inside S j) : right S i = j :=
  (right_spec _ _).2.right_unique g (right_spec _ _).1 hj

theorem splice (S : Finset ℕ) (a : ℕ) (free : a ∉ S) : Gap S (left S (some a)) (right S (some a)) := by
  have p := (left_spec S (some a)).2
  have q := (right_spec S (some a)).2
  constructor
  · exact fun x y hx hy => lt_trans (p.1 _ _ hx rfl) (q.1 _ _ rfl hy)
  · intro x hx hx₁ hx₂
    rcases lt_trichotomy x a with lt | rfl | gt
    · exact p.2 x hx hx₁ (before_some.mpr lt)
    · exact free hx
    · exact q.2 x hx (before_some.mpr gt) hx₂

theorem left_insert (S : Finset ℕ) (a : ℕ) (j : Option ℕ) (hj : Inside S j) :
    left (insert a S) j = if j = right S (some a) then some a else left S j := by
  apply Gap.left_eq
  · split
    · next eq =>
      subst j
      have h := (right_spec S (some a)).2
      refine ⟨h.1, fun x hx lt gt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | mem
      · exact Nat.lt_irrefl _ (before_some.mp lt)
      exact h.2 x mem lt gt
    · next ne =>
      have h := (left_spec S j).2
      refine ⟨h.1, fun x hx lt gt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | mem
      · refine ne (Gap.right_eq ⟨gt,fun y hy h₁ h₂ => h.2 y hy ?_ h₂⟩ hj).symm
        exact fun l _ hl r => lt_trans (lt l _ hl rfl) (h₁ _ _ rfl r)
      exact h.2 x mem lt gt
  · split
    · simp
    · exact fun x hx => Finset.mem_insert_of_mem ((left_spec S j).1 x hx)

theorem right_insert (S : Finset ℕ) (a : ℕ) (i : Option ℕ) (hi : Inside S i) :
    right (insert a S) i = if i = left S (some a) then some a else right S i := by
  apply Gap.right_eq
  · split
    · next eq =>
      subst i
      have h := (left_spec S (some a)).2
      refine ⟨h.1, fun x hx lt gt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | mem
      · exact Nat.lt_irrefl _ (before_some.mp gt)
      exact h.2 x mem lt gt
    · next ne =>
      have h := (right_spec S i).2
      refine ⟨h.1, fun x hx lt gt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | mem
      · refine ne (Gap.left_eq ⟨lt,fun y hy h₁ h₂ => h.2 y hy h₁ ?_⟩ hi).symm
        exact fun _ r l hr => lt_trans (h₂ _ _ l rfl) (gt _ r rfl hr)
      exact h.2 x mem lt gt
  · split
    · simp
    · exact fun x hx => Finset.mem_insert_of_mem ((right_spec S i).1 x hx)

theorem left_erase_self (S : Finset ℕ) (a : ℕ) :
    left (S.erase a) (some a) = left S (some a) := by
  obtain ⟨hi,h⟩ := left_spec S (some a)
  apply Gap.left_eq
  · exact ⟨h.1,fun x hx => h.2 x (Finset.mem_of_mem_erase hx)⟩
  · exact fun x hx => Finset.mem_erase.mpr ⟨ne_of_lt (h.1 _ _ hx rfl),hi x hx⟩

theorem right_erase_self (S : Finset ℕ) (a : ℕ) :
    right (S.erase a) (some a) = right S (some a) := by
  obtain ⟨hi,h⟩ := right_spec S (some a)
  apply Gap.right_eq
  · exact ⟨h.1,fun x hx => h.2 x (Finset.mem_of_mem_erase hx)⟩
  · exact fun x hx => Finset.mem_erase.mpr ⟨ne_of_gt (h.1 _ _ rfl hx),hi x hx⟩

theorem left_erase (ha : a ∈ S) (hj : Inside (S.erase a) j) :
    left (S.erase a) j = if j = right S (some a) then left S (some a) else left S j := by
  have h := left_insert _ a j hj
  rw [Finset.insert_erase ha, right_erase_self] at h
  split
  · next eq =>
    subst j
    rw [← right_erase_self, ← left_erase_self]
    exact (splice _ a (Finset.notMem_erase _ _)).left_eq (left_spec _ _).1
  · next ne => exact (h.trans (ite_eq_right ne)).symm

theorem right_erase (ha : a ∈ S) (hi : Inside (S.erase a) i) :
    right (S.erase a) i = if i = left S (some a) then right S (some a) else right S i := by
  have h := right_insert _ a i hi
  rw [Finset.insert_erase ha, left_erase_self] at h
  split
  · next eq =>
    subst i
    rw [← left_erase_self, ← right_erase_self]
    exact (splice _ a (Finset.notMem_erase _ _)).right_eq (right_spec _ _).1
  · next ne => exact (h.trans (ite_eq_right ne)).symm

theorem sup_gap (_sub : L ⊆ S) (id : a = L.sup Nat.succ) :
    Gap S (left L none) (some a) := by
  subst a
  refine ⟨fun x b hx eq => by cases eq; exact Finset.le_sup (f := Nat.succ) ((left_spec _ _).1 _ hx),
    fun x _ lo hi => ?_⟩
  apply (not_lt.mpr (Finset.sup_le (s := L) (f := Nat.succ) (a := x) ?_)) (before_some.mp hi)
  intro b hb
  exact lt_of_not_ge fun le =>
    (left_spec L none).2.2 b hb (fun y _ hy eq => by
      cases eq; exact lt_of_lt_of_le (lo _ _ hy rfl) le) before_none_right

theorem sup_left (sub : L ⊆ S) (id : a = L.sup Nat.succ) :
    left S (some a) = left L none :=
  (sup_gap sub id).left_eq (fun b hb => sub ((left_spec L none).1 b hb))

def ptr (e : ℕ ↪ ℕ) : Option ℕ → Word
  | none => .nil
  | some i => .ptr (e i)

end Neighbors

open Neighbors

def endPtr (S : Finset ℕ) (e : ℕ ↪ ℕ) := ptr e (left S none)

def candPtr (L S : Finset ℕ) (e : ℕ ↪ ℕ) := ptr e (right S (left L none))

theorem candPtr_some {L S : Finset ℕ} {a : ℕ} (e : ℕ ↪ ℕ)
    (sub : L ⊆ S) (id : a = L.sup Nat.succ) (mem : a ∈ S) : candPtr L S e = .ptr (e a) := by
  rw [candPtr, (sup_gap sub id).right_eq (inside_some.mpr mem)]
  rfl

theorem candPtr_cases (L S : Finset ℕ) (e : ℕ ↪ ℕ) :
    candPtr L S e = .nil ∨ ∃ a ∈ S, candPtr L S e = .ptr (e a) := by
  unfold candPtr
  cases h : right S (left L none) with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a,(right_spec _ _).1 a h,rfl⟩

end DCH.Opaque
