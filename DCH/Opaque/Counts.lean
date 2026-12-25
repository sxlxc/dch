module

public import DCH.Opaque.DSL
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Counts for the simulation of virtual addresses. Each live row owns one
reference to its own address, in addition to all references stored in the
registers and in live fields. This keeps a released address available exactly
while a word still refers to it. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine

variable {R F : Type} [Fintype R] [Fintype F]

def hit (w : Word) (i : ℕ) : ℕ := if w = .ptr i then 1 else 0

@[simp] theorem hit_nil (i : ℕ) : hit .nil i = 0 := by simp [hit]
@[simp] theorem hit_scalar (x : ℝ) (i : ℕ) : hit (.scalar x) i = 0 := by simp [hit]
@[simp] theorem hit_ptr (a i : ℕ) : hit (.ptr a) i = if a = i then 1 else 0 := by simp [hit]

def refs (s : Mem R F) (i : ℕ) : ℕ :=
  (∑ d, hit (s.reg d) i) + ∑ a ∈ s.heap.keys,
    (hit (.ptr a) i + ∑ f, hit (((s.heap.lookup a).getD (fun _ => .nil)) f) i)

def names : Word → Finset ℕ
  | .ptr i => {i}
  | _ => ∅

private theorem names_mem (w : Word) (i : ℕ) : i ∈ names w ↔ 0 < hit w i := by
  cases w <;> simp [names, hit, eq_comm]
  split <;> simp_all

private theorem names_card (w : Word) : (names w).card ≤ 1 := by
  cases w <;> simp [names]

def support (s : Mem R F) : Finset ℕ :=
  (Finset.univ.biUnion fun d => names (s.reg d)) ∪
    s.heap.keys.biUnion fun a => names (.ptr a) ∪
      Finset.univ.biUnion fun f => names (((s.heap.lookup a).getD (fun _ => .nil)) f)

@[simp] theorem mem_support {s : Mem R F} {i : ℕ} :
    i ∈ support s ↔ 0 < refs s i := by
  simp only [support, refs, Finset.mem_union, Finset.mem_biUnion, names_mem,
    Nat.add_pos_iff_pos_or_pos, Finset.sum_pos_iff]

private theorem card_names (r : R → Word) :
    (Finset.univ.biUnion fun d => names (r d)).card ≤ Fintype.card R := by
  simpa using Finset.card_biUnion_le_card_mul Finset.univ
    (fun d => names (r d)) 1 (fun d _ => names_card _)

theorem card_support (s : Mem R F) :
    (support s).card ≤ Fintype.card R + (Fintype.card F + 1) * s.heap.keys.card := by
  rw [Nat.mul_comm]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (card_names s.reg) ?_)
  apply Finset.card_biUnion_le_card_mul
  intro a _
  rw [Nat.add_comm]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (names_card _) (card_names _))

theorem reg_le_refs (s : Mem R F) (d : R) (i : ℕ) : hit (s.reg d) i ≤ refs s i :=
  (Finset.single_le_sum (f := fun d => hit (s.reg d) i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)).trans (Nat.le_add_right ..)

theorem live_refs {s : Mem R F} {a : ℕ} (h : a ∈ s.heap.keys) : 0 < refs s a := by
  unfold refs
  apply Nat.add_pos_right
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨a, h, Nat.add_pos_left (by simp) _⟩

theorem field_le_refs {s : Mem R F} {a : ℕ} {row : F → Word}
    (h : s.heap.lookup a = some row) (f : F) (i : ℕ) :
    hit (row f) i ≤ refs s i := by
  have ha := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some h)
  unfold refs
  refine le_trans ?_ (Nat.le_add_left ..)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)
  simp only [h, Option.getD_some]
  exact (Finset.single_le_sum (f := fun d => hit (row d) i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)).trans (Nat.le_add_left ..)

@[simp] theorem refs_empty (i : ℕ) : refs (⟨fun _ => .nil, ∅⟩ : Mem R F) i = 0 := by
  simp [refs]

private theorem sum_update [DecidableEq R] (r : R → Word) (d : R) (w : Word) (i : ℕ) :
    (∑ j, hit (Function.update r d w j) i) + hit (r d) i =
      (∑ j, hit (r j) i) + hit w i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d),
    ← Finset.sum_erase_add _ (fun j => hit (r j) i) (Finset.mem_univ d),
    Function.update_self, Nat.add_right_comm]
  congr 2
  exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

theorem refs_reg [DecidableEq R] (s : Mem R F) (d : R) (w : Word) (i : ℕ) :
    refs {s with reg := Function.update s.reg d w} i + hit (s.reg d) i =
      refs s i + hit w i := by
  simp only [refs]
  rw [Nat.add_right_comm, sum_update, Nat.add_right_comm]

omit [Fintype R] [Fintype F] in
private theorem keys_insert (s : Mem R F) (a : ℕ) (row : F → Word) :
    (s.heap.insert a row).keys = insert a s.heap.keys := by
  ext; simp [Finmap.mem_keys]

theorem refs_field [DecidableEq F] {s : Mem R F} {a : ℕ} {row : F → Word}
    (h : s.heap.lookup a = some row) (f : F) (w : Word) (i : ℕ) :
    refs {s with heap := s.heap.insert a (Function.update row f w)} i + hit (row f) i =
      refs s i + hit w i := by
  have ha := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some h)
  simp only [refs, keys_insert, Finset.insert_eq_of_mem ha]
  rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ ha]
  simp only [Finmap.lookup_insert, h, Option.getD_some, Nat.add_assoc, sum_update]
  congr 2
  exact Finset.sum_congr rfl (fun j hj => by rw [Finmap.lookup_insert_of_ne _
    (Finset.mem_erase.mp hj).1])

theorem refs_insert {s : Mem R F} {a : ℕ} (h : a ∉ s.heap.keys) (i : ℕ) :
    refs {s with heap := s.heap.insert a (fun _ => .nil)} i = refs s i + hit (.ptr a) i := by
  simp only [refs, keys_insert, Finset.sum_insert h, Finmap.lookup_insert, Option.getD_some,
    hit_nil, Finset.sum_const_zero, Nat.add_zero]
  rw [Nat.add_assoc, Nat.add_comm (hit _ i)]
  congr 1
  apply congrArg (· + hit (.ptr a) i)
  exact Finset.sum_congr rfl (fun j hj => by rw [Finmap.lookup_insert_of_ne _
    (show j ≠ a from fun e => h (e ▸ hj))])

theorem refs_erase {s : Mem R F} {a : ℕ} (h : s.heap.lookup a = some (fun _ => .nil)) (i : ℕ) :
    refs {s with heap := s.heap.erase a} i + hit (.ptr a) i = refs s i := by
  have ha := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some h)
  simp only [refs, Finmap.keys_erase]
  rw [← Finset.sum_erase_add _ _ ha, Nat.add_assoc]
  simp only [h, Option.getD_some, hit_nil, Finset.sum_const_zero, Nat.add_zero]
  congr 2
  exact Finset.sum_congr rfl (fun j hj => by rw [Finmap.lookup_erase_ne
    (Finset.mem_erase.mp hj).1])

end DCH.Opaque
