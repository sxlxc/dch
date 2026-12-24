module

public import DCH.Kinetic.Lifetime
public import DCH.Bootstrap
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Integer degree selection for the kinetic bootstrap. A small constant
in the degree is important inside an arbitrary monotone deletion budget. -/

@[expose] public section

namespace DCH.Kinetic

/-- In the epoch starting at 2^j, round the degree down to a power of two.
For j ≥ 256 the degree lies between j/16 and j/8. -/
def degreeLog (j : ℕ) := Nat.log 2 j - 3
def degree (j : ℕ) := 2^degreeLog j
def blockCap (j : ℕ) := (degree j-1)*(1+(j+1)/degreeLog j)

theorem epoch_blocks {j n : ℕ} (hj : 256 ≤ j) (hn : n ≤ 2^(j+1)) :
    (Blocks.schedule (degree j) n).sum ≤ blockCap j ∧
    (Blocks.schedule (degree j) n).length * (degreeLog j+1) ≤ 4*j ∧
    blockCap j * (Nat.log 2 j+1) ≤ j^2 := by
  let l := Nat.log 2 j
  let p := degreeLog j
  have hl : 8 ≤ l := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hp : p+3 = l := by dsimp [p,degreeLog,l]; omega
  have hp0 : 0 < p := by omega
  have h₁ : 2^l ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hdeg : degree j*8 ≤ j := by
    change 2^p*2^3 ≤ j
    rw [←pow_add,hp]
    exact h₁
  have hdeg2 : 2 ≤ degree j := by
    exact (show 2^1 ≤ 2^p from Nat.pow_le_pow_right (by decide) hp0)
  have hlJ : l+1 ≤ j := by
    have hle : l < 2^l := Nat.lt_two_pow_self
    omega
  have hlog : Nat.log (degree j) n ≤ (j+1)/p := by
    have := Nat.log_mono_right (b := degree j) hn
    simpa [degree,Nat.log_pow_left,Nat.log_pow (by decide : 1<2),p] using this
  have ⟨hlen,hsum⟩ := Blocks.rank_bound hdeg2 n
  have hc := Nat.div_mul_le_self (j+1) p
  let h := 1+(j+1)/p
  have hh : h*p ≤ p+j+1 := by dsimp [h]; nlinarith
  have hp2 : l+1 ≤ 2*p := by omega
  have hx : h*(l+1) ≤ 8*j := by
    have hm := Nat.mul_le_mul_left h hp2
    nlinarith
  constructor
  · unfold blockCap
    exact hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hlog 1))
  constructor
  · have h1 : (Blocks.schedule (degree j) n).length ≤ h := hlen.trans (Nat.add_le_add_left hlog 1)
    have hp1 : p+1 ≤ 2*p := by omega
    have hm := (Nat.mul_le_mul h1 hp1).trans (show h*(2*p) ≤ 4*j by nlinarith)
    exact hm
  · have hcap : (degree j-1)*h ≤ degree j*h := Nat.mul_le_mul_right h (Nat.sub_le ..)
    have he := Nat.mul_le_mul_left (degree j) hx
    have hf := Nat.mul_le_mul_right j hdeg
    change ((degree j-1)*h)*(l+1) ≤ j^2
    nlinarith [Nat.mul_le_mul_right (l+1) hcap]

/-- The integer block cap respects the precise logarithmic argument in
the paper at the start of the epoch, including the leading factor two.
No smoothness of D is used. -/
theorem real_block_cap {j : ℕ} (hj : 256 ≤ j) :
    (2*blockCap j:ℝ) ≤ 2 * (j:ℝ)^2 / Real.logb 2 j := by
  have hb := (epoch_blocks (n := 0) hj (Nat.zero_le _)).2.2
  have hl := Nat.lt_pow_succ_log_self (by decide : 1<2) j
  have hjR : (256:ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0:ℝ) < j := by linarith
  have htwo : (1:ℝ)<2 := by norm_num
  have hlogpos := Real.logb_pos htwo (by linarith : 1 < (j:ℝ))
  have hlR : (j:ℝ) ≤ 2^(Nat.log 2 j+1) := by exact_mod_cast hl.le
  have hlog := Real.logb_le_logb_of_le htwo hjpos hlR
  rw [Real.logb_pow,Real.logb_self_eq_one htwo,mul_one,Nat.cast_add,Nat.cast_one] at hlog
  have hbR : (blockCap j:ℝ)*((Nat.log 2 j:ℝ)+1) ≤ j^2 := by exact_mod_cast hb
  apply (le_div_iff₀ hlogpos).mpr
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (blockCap j) (α := ℝ))]

end DCH.Kinetic
