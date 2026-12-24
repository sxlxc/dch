module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-! Section 11.1's two-list algorithm permits an arbitrary nondecreasing
capacity. A single fixed capacity function with infinitely many jumps
violates the claimed query bound for every choice of insertion tree. -/

@[expose] public section

namespace DCH.Lower.Tradeoff

/-- Occupancies after a new insertion, disregarding the order of either list.
At a capacity increase the two lists are concatenated. Their union retains
every tree. -/
inductive Place (s : ℕ) : Multiset ℕ → Multiset ℕ → Prop
  | create (ts : Multiset ℕ) (full : ∀ t ∈ ts, s ≤ t) : Place s ts (1 ::ₘ ts)
  | fill (others : Multiset ℕ) (t : ℕ) (room : t < s) :
      Place s (t ::ₘ others) ((t+1) ::ₘ others)

theorem Place.exists_next (s : ℕ) (ts : Multiset ℕ) : ∃ us, Place s ts us := by
  by_cases h : ∃ t ∈ ts, t < s
  · obtain ⟨t,ht,hs⟩ := h
    obtain ⟨others,rfl⟩ := Multiset.exists_cons_of_mem ht
    exact ⟨_,.fill others t hs⟩
  · exact ⟨_,.create ts (by push Not at h; exact h)⟩

def milestone (j : ℕ) := 2^(2^j)

/-- Round down to the previous milestone, starting at capacity one. -/
def jumpCapacity (n : ℕ) := min (max 1 n) (milestone (Nat.log 2 (Nat.log 2 n)))

theorem jumpCapacity_mono : Monotone jumpCapacity := by
  intro n m h
  apply min_le_min (max_le_max_left 1 h)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_right (by decide) (Nat.log_mono_right (Nat.log_mono_right h))

private theorem milestone_pos (j : ℕ) : 0 < milestone j := by unfold milestone; positivity

private theorem milestone_succ (j : ℕ) : milestone (j+1) = milestone j * milestone j := by
  simp only [milestone,pow_succ, Nat.mul_two,pow_add]

private theorem at_jump (j : ℕ) : jumpCapacity (milestone j) = milestone j := by
  simp [jumpCapacity,milestone,Nat.log_pow]

private theorem before_jump {j n : ℕ} (h : n < milestone (j+1)) : jumpCapacity n ≤ milestone j := by
  apply (min_le_right ..).trans
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
  exact Nat.log_lt_of_lt_pow' (by positivity) h

/-- A history records the possible choices among all nonfull trees. -/
def CapacityHistory (H : ℕ → Multiset ℕ) : Prop :=
  H 0 = 0 ∧ ∀ n, Place (jumpCapacity (n+1)) (H n) (H (n+1))

theorem capacityHistory_exists : ∃ H, CapacityHistory H := by
  classical
  let H : ℕ → Multiset ℕ := Nat.rec 0 (fun n ts => (Place.exists_next (jumpCapacity (n+1)) ts).choose)
  exact ⟨H,rfl,fun n => (Place.exists_next (jumpCapacity (n+1)) (H n)).choose_spec⟩

private theorem history_sizes {H : ℕ → Multiset ℕ} (h : CapacityHistory H) (n : ℕ) :
    (H n).sum = n ∧ ∀ t ∈ H n, t ≤ jumpCapacity n := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    have hold (t) (ht : t ∈ H n) := (ih.2 t ht).trans (jumpCapacity_mono (Nat.le_succ n))
    have hpos : 0 < jumpCapacity (n+1) := lt_min (by positivity) (milestone_pos _)
    have hstep := h.2 n
    generalize H n = ts at ih hold hstep
    generalize H (n+1) = us at hstep ⊢
    cases hstep with
    | create xs _ => simp_all [Multiset.sum_cons,add_comm]; omega
    | fill xs t room =>
      simp only [Multiset.sum_cons,Multiset.mem_cons,forall_eq_or_imp] at ih hold ⊢
      exact ⟨by omega,by omega,hold.2⟩

private theorem sum_le_slots (ts : Multiset ℕ) (s : ℕ) (hs : ∀ t ∈ ts, t ≤ s) :
    ts.sum ≤ ts.card*s := by
  induction ts using Multiset.induction_on with
  | empty => simp
  | cons a ts ih =>
    have ha := hs a (by simp)
    have hsum := ih (by intro t ht; exact hs t (by simp [ht]))
    simp [Nat.add_mul]
    omega

theorem slots_at_jump {H : ℕ → Multiset ℕ} (h : CapacityHistory H) (j : ℕ) :
    milestone j ≤ (H (milestone (j+1))).card := by
  let s := milestone j
  let n := milestone (j+1) - 1
  have he : n+1 = milestone (j+1) := by dsimp [n]; have := milestone_pos (j+1); omega
  have hn : n+1 = s*s := he.trans (milestone_succ j)
  have hs : 2 ≤ s := by
    dsimp [s,milestone]
    exact Nat.le_pow (by positivity)
  obtain ⟨hpop,hold⟩ := history_sizes h n
  have hcap := before_jump (show n < milestone (j+1) by omega)
  have hcount := sum_le_slots (H n) s (fun t ht => (hold t ht).trans hcap)
  rw [hpop] at hcount
  have hle : s ≤ (H n).card := by
    by_contra! hlt
    have hmul := Nat.mul_le_mul_right s hlt
    nlinarith
  have hstep := h.2 n
  rw [←he]
  apply hle.trans
  generalize H n = ts at hstep ⊢
  generalize H (n+1) = us at hstep ⊢
  cases hstep <;> simp

/-- At arbitrarily large sizes the required number of per-tree queries is
larger than any constant times the proposed (n/s) log₂ s envelope. -/
theorem changing_capacity_counterexample {H : ℕ → Multiset ℕ} (h : CapacityHistory H)
    (C N : ℕ) : ∃ n ≥ N,
      C * ((n / jumpCapacity n) * Nat.log 2 (jumpCapacity n)) < (H n).card := by
  let j := max (2*C+2) (N+2)
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hC : 2*C < 2^j := by have : j < 2^j := Nat.lt_two_pow_self; dsimp [j] at *; omega
  have aux : ∀ k : ℕ, 2*(k+2) ≤ 2^(k+2) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.succ_add, pow_succ]; omega
  have hjpow : 2*j ≤ 2^j := by simpa [Nat.sub_add_cancel hj] using aux (j-2)
  have hlarge : (2^j)*(2^j) ≤ milestone j := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hratio : C * 2^(j+1) < milestone j := by
    have hmul := Nat.mul_lt_mul_of_pos_right hC (show 0 < 2^j by positivity)
    rw [pow_succ]; nlinarith
  refine ⟨milestone (j+1),?_,?_⟩
  · have h₁ : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    have h₂ : 2^(j+1) < 2^(2^(j+1)) := Nat.lt_two_pow_self
    change N ≤ 2^(2^(j+1))
    have := le_max_right (2*C+2) (N+2)
    omega
  · rw [at_jump,Nat.div_self (milestone_pos _),Nat.one_mul]
    have hlog : Nat.log 2 (milestone (j+1)) = 2^(j+1) := Nat.log_pow (by decide) _
    rw [hlog]
    exact hratio.trans_le (slots_at_jump h j)

end DCH.Lower.Tradeoff
