module

public import DCH.Kinetic.IndexedRebuild

/-! Doubling the insertion-history capacity pays for rebuilding at the
next logarithmic-method degree. A separate bank funds initialization at
the first query time even when arbitrarily many updates precede it. -/

@[expose] public section

namespace DCH.Kinetic

open Rebuild

def epochIndex (n : ℕ) := max 256 (Nat.log 2 n)

theorem epochIndex_large (n : ℕ) : 256 ≤ epochIndex n := le_max_left ..

theorem epochIndex_room (n : ℕ) : n < 2^(epochIndex n+1) :=
  (Nat.lt_pow_succ_log_self (by decide) n).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ (le_max_right ..)))

theorem epochIndex_step (n : ℕ) :
    epochIndex (n+1) = epochIndex n ∨
      (n+1 = 2^(epochIndex n+1) ∧ epochIndex (n+1) = epochIndex n+1) := by
  let j := epochIndex n
  have room := epochIndex_room n
  have mono : j ≤ epochIndex (n+1) := max_le_max_left 256 (Nat.log_mono_right (Nat.le_succ n))
  by_cases eq : n+1 = 2^(j+1)
  · right; refine ⟨eq,?_⟩
    rw [epochIndex,eq,Nat.log_pow (by decide : 1<2)]
    exact max_eq_right (by have := epochIndex_large n; omega)
  · left; apply le_antisymm _ mono
    apply max_le (epochIndex_large n)
    apply Nat.le_of_lt_succ
    apply (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2
    change n+1 < 2^(j+1); change n < 2^(j+1) at room; omega

theorem epochIndex_log (n : ℕ) : epochIndex n+1 ≤ 257*logBudget n := by
  have hm := (Nat.log_mono_right (b := 2) (Nat.le_succ n)).trans (Nat.log_le_clog ..)
  change Nat.log 2 n ≤ Nat.clog 2 (n+1) at hm
  unfold epochIndex logBudget; omega

theorem epochIndex_space (n : ℕ) : 2^epochIndex n ≤ 2^256+n := by
  by_cases h : Nat.log 2 n ≤ 256
  · rw [epochIndex,max_eq_left h]; omega
  · rw [epochIndex,max_eq_right (le_of_not_ge h)]
    have hn : n ≠ 0 := by rintro rfl; simp at h
    have := Nat.pow_log_le_self 2 hn; omega

def growthBank (j n : ℕ) := (n-2^j)*(j+1)

theorem growth_deposit (j n : ℕ) : growthBank j (n+1) ≤ growthBank j n + (j+1) := by
  unfold growthBank
  have le : n+1-2^j ≤ (n-2^j)+1 := by omega
  have := Nat.mul_le_mul_right (j+1) le; rw [Nat.succ_mul] at this; exact this

theorem growth_release {n j} (large : 256 ≤ j) (endEpoch : n = 2^(j+1)) :
    n*((j+1)+1) + 2^j + 2^(j+1) + 1 ≤ 8*growthBank j n ∧ growthBank (j+1) n = 0 := by
  subst n
  have pos : 1 ≤ (2:ℕ)^j := pow_pos (by decide : 0 < (2:ℕ)) _
  have e : 2^(j+1)-2^j = 2^j := by rw [pow_succ]; omega
  refine ⟨?_,by simp [growthBank]⟩
  rw [growthBank,e,pow_succ]
  nlinarith [Nat.mul_le_mul_right (2^j) large]

theorem size_times_log (n : ℕ) : n*logBudget n ≤ 6*bank n := by
  let m := n/2
  have pos : 1 ≤ logBudget m := Nat.le_add_right ..
  have log := logBudget_twice (n := m) (m := n) (by dsimp [m]; omega)
  have dp := bank_saved m (n-m)
  have low : m ≤ n := Nat.div_le_self ..
  rw [Nat.add_sub_of_le low] at dp
  have half : n ≤ 2*(n-m) := by dsimp [m]; omega
  have up := Nat.mul_le_mul half log
  nlinarith [Nat.mul_le_mul_left (n-m) pos]

theorem first_query_allowance (n : ℕ) :
    n*(epochIndex n+1)+2^epochIndex n+2^epochIndex n+1 ≤
      1600*(bank n+n)+2*(2^256)+1 := by
  have lg := Nat.mul_le_mul_left n (epochIndex_log n)
  have cost := size_times_log n
  have sp := epochIndex_space n
  nlinarith

end DCH.Kinetic
