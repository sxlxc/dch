module

public import DCH.Kinetic.Events

/-! Quantitative deletion bounds for the two kinetic bootstraps. -/

@[expose] public section

namespace DCH.Kinetic

/-- Exact secondary-history argument in an epoch. -/
def boost (D : ℕ → ℕ) (n : ℕ) := D (2*blockCap (Nat.log 2 n)) + logBudget n

def baseCost (n : ℕ) := n*logBudget n

theorem epoch_first_round {j : ℕ} (hj : 256 ≤ j) : baseCost (2*blockCap j) ≤ 18*j^2 := by
  let B := blockCap j
  let L := Nat.log 2 j+1
  have hb : B*L ≤ j^2 := (epoch_blocks (n := 0) hj (Nat.zero_le _)).2.2
  have hB : B ≤ j^2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hb
  have hg : 2*B ≤ j^3 := by
    have hh := Nat.mul_le_mul_right (j^2) (show 2 ≤ j by omega)
    nlinarith
  have hjL : logBudget j ≤ L+2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
    have hc := Nat.clog_le_of_le_pow (b := 2) (x := j+1) (y := Nat.log 2 j+1) (by omega)
    dsimp [L,logBudget]; omega
  have hpos : 1 ≤ L := Nat.succ_pos _
  have hlog := (Rebuild.logBudget_mono hg).trans (Parametric.logBudget_power j 3)
  have hlog' : logBudget (2*B) ≤ 9*L := by
    have hL : 2 ≤ L := by
      have : 1 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
      dsimp [L]; omega
    omega
  change 2*B*logBudget (2*B) ≤ _
  nlinarith [Nat.mul_le_mul_left (2*B) hlog']

theorem rounded_first_round : ∃ C : ℕ, ∀ n, boost baseCost n ≤ C*(logBudget n)^2 := by
  let K := (Finset.range 256).sup (fun j => baseCost (2*blockCap j))
  refine ⟨K+19,fun n => ?_⟩
  let j := Nat.log 2 n
  let L := logBudget n
  have hL : 1 ≤ L := Nat.le_add_right 1 _
  have hlarge : L ≤ L^2 := by nlinarith [Nat.mul_le_mul_left L hL]
  have hK : K ≤ K*L^2 := Nat.le_mul_of_pos_right _ (by omega)
  have hlog : j ≤ L := by
    have h := Nat.pow_log_le_self 2 (x := n)
    by_cases h0 : n = 0
    · simp [j,h0]
    · have hle := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
      have hp : 2^j ≤ 2^(Nat.clog 2 (n+1)) := (h h0).trans ((Nat.le_succ _).trans hle)
      have hj := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp
      dsimp [L,logBudget]; omega
  change baseCost (2*blockCap j)+L ≤ (K+19)*L^2
  by_cases hj : 256 ≤ j
  · have hb := epoch_first_round hj
    have hs := Nat.pow_le_pow_left hlog 2
    nlinarith
  · have hb : baseCost (2*blockCap j) ≤ K := Finset.le_sup (f := fun j => baseCost (2*blockCap j))
      (Finset.mem_range.mpr (lt_of_not_ge hj))
    nlinarith

theorem rounded_second_round {D : ℕ → ℕ} {C : ℕ} (hD : ∀ m, D m ≤ C*(logBudget m)^2) :
    ∃ K : ℕ, ∀ n, boost D n ≤ K*logBudget n := by
  obtain ⟨U,hU⟩ := Parametric.logBudget_pow_le_linear 2
  let J := (Finset.range 256).sup (fun j => D (2*blockCap j))
  refine ⟨J+50*C*U+1,fun n => ?_⟩
  let j := Nat.log 2 n
  let L := logBudget n
  have hL : 1 ≤ L := Nat.le_add_right 1 _
  have hJ := Nat.le_mul_of_pos_right J (show 0<L by omega)
  change D (2*blockCap j)+L ≤ (J+50*C*U+1)*L
  by_cases hj : 256 ≤ j
  · have hb := (epoch_blocks (n := 0) hj (Nat.zero_le _)).2.2
    have hB : blockCap j ≤ j^2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hb
    have hg : 2*blockCap j ≤ j^3 := by
      have hh := Nat.mul_le_mul_right (j^2) (show 2 ≤ j by omega)
      nlinarith
    have hlog := (Rebuild.logBudget_mono hg).trans (Parametric.logBudget_power j 3)
    have hlog' : logBudget (2*blockCap j) ≤ 5*logBudget j := by
      have : 1 ≤ logBudget j := Nat.le_add_right 1 _
      omega
    have hb' := (hD _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog' 2))
    have hjL : j+1 ≤ L := by
      have h0 : n ≠ 0 := by rintro rfl; simp [j] at hj
      have hle := Nat.le_pow_clog (by decide : 1<2) (n+1)
      have hp : 2^j ≤ 2^(Nat.clog 2 (n+1)) := (Nat.pow_log_le_self 2 h0).trans ((Nat.le_succ _).trans hle)
      have hc := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp
      dsimp [L,logBudget]; omega
    have hh := (hU j).trans (Nat.mul_le_mul_left U hjL)
    nlinarith [Nat.mul_le_mul_left (25*C) hh]
  · have hh : D (2*blockCap j) ≤ J := Finset.le_sup (f := fun j => D (2*blockCap j))
      (Finset.mem_range.mpr (lt_of_not_ge hj))
    nlinarith [Nat.zero_le (C*U*L)]

end DCH.Kinetic
