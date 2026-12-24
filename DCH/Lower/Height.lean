module

public import DCH.Lower.Components
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace DCH.Lower

set_option exponentiation.threshold 600 in
/-- Numerical part of paper Lemma 28, with exact integer certifications of the
two logarithmic inequalities needed for the printed constant. -/
theorem height_of_power_bound {n k h : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n)
    (hb : (k + 1)^n ≤ 2^h * 3^(n+k+h)) : n * Real.logb 2 k / 57 ≤ h := by
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hhR : (0 : ℝ) ≤ h := by positivity
  have hnR : (0 : ℝ) ≤ n := by positivity
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hbR : (k+1 : ℝ)^n ≤ 2^h * 3^(n+k+h) := by exact_mod_cast hb
  have hlog := Real.logb_le_logb_of_le (b := 2) htwo (by positivity) hbR
  rw [Real.logb_mul (by positivity) (by positivity)] at hlog
  simp only [Real.logb_pow, Real.logb_self_eq_one htwo, mul_one, Nat.cast_add] at hlog
  have h₃ := Real.logb_le_logb_of_le (b := 2) htwo (by positivity)
    (show (3:ℝ)^5 ≤ 2^8 by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo] at h₃
  have h₁₀ := Real.logb_le_logb_of_le (b := 2) htwo (by positivity)
    (show ((3:ℝ)^570) ≤ 10^272 by norm_num)
  rw [Real.logb_pow, Real.logb_pow] at h₁₀
  norm_num only [Nat.cast_ofNat, mul_one] at h₃ h₁₀
  have hkl := Real.logb_le_logb_of_le htwo (by norm_num : (0:ℝ) < 10) hkR
  have hsucc := Real.logb_le_logb_of_le htwo (by linarith : 0 < (k:ℝ))
    (by linarith : (k:ℝ) ≤ k+1)
  have hpos := Real.logb_nonneg htwo (by norm_num : (1:ℝ) ≤ 3)
  have hlog₃ : 0 ≤ (8:ℝ) - 5 * Real.logb 2 3 := by linarith
  have hlogk : 0 ≤ 272 * Real.logb 2 k - 570 * Real.logb 2 3 := by linarith
  nlinarith [mul_nonneg hnR (sub_nonneg.mpr hsucc),
    mul_nonneg (sub_nonneg.mpr hknR) hpos, mul_nonneg hhR hlog₃, mul_nonneg hnR hlogk]


set_option exponentiation.threshold 600 in
/-- Keeping the k+1 gaps at k=10 recovers the same printed constant even if
each path vertex contributes two auxiliary real coordinates. -/
theorem height_of_two_witness_power_bound {n k h : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n)
    (hb : (k + 1)^n ≤ 2^h * 3^(n+k+2*h)) : n * Real.logb 2 k / 57 ≤ h := by
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hhR : (0 : ℝ) ≤ h := by positivity
  have hnR : (0 : ℝ) ≤ n := by positivity
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hbR : (k+1 : ℝ)^n ≤ 2^h * 3^(n+k+2*h) := by exact_mod_cast hb
  have hl := Real.logb_le_logb_of_le (b := 2) htwo (by positivity) hbR
  rw [Real.logb_mul (by positivity) (by positivity)] at hl
  simp only [Real.logb_pow, Real.logb_self_eq_one htwo, mul_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hl
  have h₃ := Real.logb_le_logb_of_le (b := 2) htwo (by positivity)
    (show (3:ℝ)^5 ≤ 2^8 by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo] at h₃
  have hc := Real.logb_le_logb_of_le (b := 2) htwo (by positivity)
    (show ((3:ℝ)^570) ≤ 11^264 by norm_num)
  rw [Real.logb_pow, Real.logb_pow] at hc
  norm_num only [Nat.cast_ofNat, mul_one] at h₃ hc
  have hk1 : 11 ≤ (k:ℝ)+1 := by linarith
  have hkl := Real.logb_le_logb_of_le htwo (by norm_num : (0:ℝ)<11) hk1
  have hsucc := Real.logb_le_logb_of_le htwo (by linarith : 0 < (k:ℝ))
    (by linarith : (k:ℝ) ≤ k+1)
  have hpos := Real.logb_nonneg htwo (by norm_num : (1:ℝ) ≤ 3)
  have hlog₃ : 0 ≤ (8:ℝ) - 5 * Real.logb 2 3 := by linarith
  have hlogk : 0 ≤ 264 * Real.logb 2 (k+1) - 570 * Real.logb 2 3 := by linarith
  nlinarith [mul_nonneg hnR (sub_nonneg.mpr hsucc),mul_nonneg (sub_nonneg.mpr hknR) hpos,
    mul_nonneg hhR hlog₃,mul_nonneg hnR hlogk]

theorem height_of_component_bounds {n k h : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n)
    {W : Set (Input n k)} (hcount : (k+1 : ℕ∞)^n ≤ ENat.card (ConnectedComponents W))
    (hupper : ENat.card (ConnectedComponents W) ≤ 2^h * 3^(n+k+h)) :
    n * Real.logb 2 k / 57 ≤ h := by
  apply height_of_power_bound hk hkn
  exact_mod_cast hcount.trans hupper

/-- Query-side arithmetic of Theorem 31. The initialization budget may depend on
k arbitrarily. The bound applies to an arbitrary number of subsequent queries. -/
theorem query_of_mixed_budget {k : ℕ} (q P : ℝ)
    (hmixed : ∀ n : ℕ, k ≤ n → n * Real.logb 2 k / 57 ≤ P + n*q) :
    Real.logb 2 k / 57 ≤ q := by
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (P / (Real.logb 2 k / 57 - q))
  let n := max k m
  have hn : (m:ℝ) ≤ n := by exact_mod_cast le_max_right k m
  have hbound := hmixed n (le_max_left _ _)
  have hpos : 0 < Real.logb 2 k / 57 - q := sub_pos.mpr h
  have he := (div_lt_iff₀ hpos).1 (lt_of_lt_of_le hm hn)
  linarith

/-- Insertion-side arithmetic of Theorem 30. Here the linear overhead covers
the order test, transformations, and control steps. The multiplier covers simulation. -/
theorem insert_of_mixed_budget {n : ℕ} (hn : 0 < n) {I q C : ℝ}
    (hi : 1 ≤ I) (hq : 1 ≤ q) (hc : 1 ≤ C)
    (hmixed : ∀ k : ℕ, 10 ≤ k → k ≤ n →
      n * Real.logb 2 k / 57 ≤ C * (n*I + k*q + n + k)) :
    max 1 (Real.logb 2 (n/q)) ≤ (229*C) * I := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hqR : 0 < q := by linarith
  have hcI : I ≤ C*I := by nlinarith [mul_nonneg (by linarith : 0 ≤ C-1) (by linarith : 0 ≤ I)]
  refine max_le (by nlinarith) ?_
  let r := (n:ℝ)/q
  let k := ⌊r⌋₊
  have hr : 0 < r := div_pos hnR hqR
  have hf : (k:ℝ) ≤ r := Nat.floor_le hr.le
  have hs : r < k + 1 := Nat.lt_floor_add_one _
  have htwo : (1:ℝ) < 2 := by norm_num
  change Real.logb 2 r ≤ _
  by_cases hsmall : k < 10
  · have hkR : (k:ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
    have hl := Real.logb_le_logb_of_le htwo hr (show r ≤ 2^4 by norm_num; linarith)
    rw [Real.logb_pow, Real.logb_self_eq_one htwo] at hl
    norm_num at hl
    nlinarith
  · have hk : 10 ≤ k := Nat.le_of_not_gt hsmall
    have hrn : r ≤ n := (div_le_iff₀ hqR).2 (by nlinarith)
    have hknR : (k:ℝ) ≤ n := hf.trans hrn
    have hkn : k ≤ n := by exact_mod_cast hknR
    have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
    have hprod : (k:ℝ)*q ≤ n := (le_div_iff₀ hqR).mp hf
    have hbudget := hmixed k hk hkn
    have hlin : (n:ℝ)*I + k*q + n+k ≤ n * (I+3) := by nlinarith
    have hineq : (n:ℝ) * (Real.logb 2 k / 57) ≤ n * (C*(I+3)) := by
      nlinarith [mul_le_mul_of_nonneg_left hlin (by linarith : 0 ≤ C)]
    have hlk := (mul_le_mul_iff_right₀ hnR).1 hineq
    have hrk : r ≤ 2*k := by linarith
    have hlr := Real.logb_le_logb_of_le htwo hr hrk
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one htwo] at hlr
    nlinarith [mul_nonneg (by linarith : 0 ≤ I-1) (by linarith : 0 ≤ C)]

end DCH.Lower
