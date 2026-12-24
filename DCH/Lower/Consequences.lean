module

public import DCH.Lower.Amortized

/-! The two asymptotic examples following the proof of Theorem 2. The results
use the same positive constants and sufficiently large sizes as the usual
O and Ω notation. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

/-- Polynomially sublinear queries require logarithmic insertion time. This
works for each Section 11 interface with the same insertion trade-off. -/
theorem logarithmic_insert_of_sublinear_queries {I q : ℕ → ℝ} {ε : ℝ}
    (he : 0 < ε) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 0 < q n)
    (hlb : ∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A*I n)
    (hsub : ∃ K > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, q n ≤ K*(n:ℝ)^(1-ε)) :
    ∃ A > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, Real.logb 2 n ≤ A*I n := by
  obtain ⟨A,hA,hlb⟩ := hlb
  obtain ⟨K,hK,N,hsub⟩ := hsub
  let L := max 0 (Real.logb 2 K)
  have hL : 0 ≤ L := le_max_left _ _
  refine ⟨(A+L)/ε,by positivity,max 1 N,fun n hn => ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0<1) ((le_max_left _ _).trans hn)
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hq n)
    (hsub n ((le_max_right _ _).trans hn))
  rw [Real.logb_mul hK.ne' (Real.rpow_pos_of_pos hp _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hp] at hh
  have hl := (le_max_right _ _).trans (hlb n hn')
  rw [Real.logb_div hp.ne' (hq n).ne'] at hl
  have hLI : Real.logb 2 K ≤ L*I n := (show Real.logb 2 K ≤ L from le_max_right _ _).trans
    (by simpa using mul_le_mul_of_nonneg_left (hi n) hL)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ he).2
  linarith

/-- Log-log insertion time forces a query time at least n divided by
a fixed power of the logarithm. -/
theorem query_of_loglog_insert {I q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (hlb : ∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A*I n)
    (hins : ∃ K > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, I n ≤ K*Real.logb 2 (Real.logb 2 n)) :
    ∃ d > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, n/(Real.logb 2 n)^d ≤ q n := by
  obtain ⟨A,hA,hlb⟩ := hlb
  obtain ⟨K,hK,N,hins⟩ := hins
  refine ⟨A*K,by positivity,max 2 N,fun n hn => ?_⟩
  have hn' : 2 ≤ n := (le_max_left _ _).trans hn
  have htwo : (1:ℝ) < 2 := by norm_num
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.logb_pos htwo hp
  have he := ((le_max_right _ _).trans (hlb n (by omega))).trans
    (mul_le_mul_of_nonneg_left (hins n ((le_max_right _ _).trans hn)) hA.le)
  have hratio := (Real.logb_le_iff_le_rpow htwo (div_pos (by linarith : (0:ℝ)<n) (hq n))).1 he
  rw [←mul_assoc,mul_comm (A*K),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hlog] at hratio
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hlog _)).2
  simpa [mul_comm] using (div_le_iff₀ (hq n)).1 hratio

end DCH.Lower
