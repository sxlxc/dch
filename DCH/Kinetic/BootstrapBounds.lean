module

public import DCH.Kinetic.Bootstrap
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Compare the constructed degree schedule with the exact logarithmic
argument in Lemma 7. In particular no fixed multiplier is moved inside an
arbitrary monotone deletion function. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Rebuild

theorem cap_attained (n : ℕ) : ∃ m ≤ n, historyCap n = 2*blockCap (epochIndex m) := by
  obtain ⟨m,mem,eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1)) (by simp) (fun k => 2*blockCap (epochIndex k))
  exact ⟨m,Nat.le_of_lt_succ (Finset.mem_range.mp mem),eq⟩

private theorem ratio_mono {x y : ℝ} (large : 256 ≤ x) (xy : x ≤ y) :
    2*x^2 / Real.logb 2 x ≤ 2*y^2 / Real.logb 2 y := by
  have ep : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans (by linarith)
  have pos : 0 < x := by linarith
  have yp := pos.trans_le xy
  have xl := Real.log_pos (by linarith : 1 < x)
  have yl := Real.log_pos (by linarith : 1 < y)
  have up := Real.log_div_self_antitoneOn ep (ep.trans xy) xy
  have cross := (div_le_div_iff₀ yp pos).mp up
  have left := mul_le_mul_of_nonneg_left cross pos.le
  have right := mul_le_mul_of_nonneg_left xy (mul_nonneg xl.le yp.le)
  have base := Real.log_pos (by norm_num : 1 < (2:ℝ))
  rw [Real.logb,Real.logb,div_div_eq_mul_div,div_div_eq_mul_div,div_le_div_iff₀ xl yl]
  nlinarith [mul_le_mul_of_nonneg_right (show x^2*Real.log y ≤ y^2*Real.log x by nlinarith) base.le]

theorem paper_history_cap {n : ℕ} (large : 2^256 ≤ n) :
    (historyCap n : ℝ) ≤ 2*(Real.logb 2 n)^2 / Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨m,le,eq⟩ := cap_attained n
  let j := epochIndex m
  have hlo : 256 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) large
  have upper : j ≤ Nat.log 2 n := max_le hlo (Nat.log_mono_right le)
  have hn : n ≠ 0 := by intro h; subst n; norm_num at large
  have leN := (Nat.pow_le_pow_right (by decide : 0 < 2) upper).trans (Nat.pow_log_le_self 2 hn)
  have pos : (0:ℝ) < 2^j := by positivity
  have two : (1:ℝ) < 2 := by norm_num
  have log := Real.logb_le_logb_of_le two pos (by exact_mod_cast leN : (2:ℝ)^j ≤ n)
  rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one] at log
  have small := real_block_cap (j := j) (epochIndex_large m)
  rw [eq,Nat.cast_mul,Nat.cast_ofNat]
  exact small.trans (ratio_mono (by exact_mod_cast epochIndex_large m) log)

theorem first_boost_bound (n : ℕ) :
    boostBudget (fun m => m*logBudget m) n ≤ 1100000*(logBudget n)^2 := by
  obtain ⟨m,le,cap⟩ := cap_attained n
  let j := epochIndex m
  have big := epochIndex_large m
  have main := (epoch_blocks big (n := 0) (Nat.zero_le _)).2.2
  have price := (epoch_scales big).2.2.1
  have d : degreeLog j ≤ Nat.log 2 j := Nat.sub_le ..
  change logBudget (2*blockCap j) ≤ 8*(degreeLog j+1) at price
  change blockCap j*(Nat.log 2 j+1) ≤ j^2 at main
  have cost := Nat.mul_le_mul_left (2*blockCap j) (price.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ d)))
  have bound := (epochIndex_log m).trans (Nat.mul_le_mul_left 257 (logBudget_mono le))
  have power := Nat.pow_le_pow_left (Nat.le_of_succ_le bound) 2
  have logpos : 1 ≤ logBudget n := Nat.le_add_right ..
  have lg := Nat.mul_le_mul_right (logBudget n) logpos
  unfold boostBudget; rw [cap]
  change logBudget n + (2*blockCap j)*logBudget (2*blockCap j) ≤ _
  nlinarith

theorem second_boost_bound :
    ∃ C : ℕ, ∀ n, boostBudget (boostBudget (fun m => m*logBudget m)) n ≤ C*logBudget n := by
  obtain ⟨C,hC⟩ := Parametric.logBudget_pow_le_linear 2
  refine ⟨(1100000*32*32*2)*C+1,fun n => ?_⟩
  let L := logBudget n
  let b := historyCap n
  have lpos : 1 ≤ L := Nat.le_add_right ..
  have bpos : 1 ≤ logBudget b := Nat.le_add_right ..
  have small := first_boost_bound n
  change L+b*logBudget b ≤ 1100000*L^2 at small
  have bnd : b ≤ 2^21*L^2 := by
    have u := Nat.mul_le_mul_left b bpos
    have co := Nat.mul_le_mul_right (L^2) (by norm_num : 1100000 ≤ (2:ℕ)^21)
    omega
  have clog : b+1 ≤ 2^(21+2*Nat.clog 2 (L+1)+1) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (L+1)
    have sq := Nat.pow_le_pow_left ((Nat.le_succ _).trans h) 2
    have u := Nat.mul_le_mul_left (2^21) sq
    rw [pow_succ,pow_add,pow_mul']
    have hp : 0 < 2^(21+2*Nat.clog 2 (L+1)) := pow_pos (by decide : 0 < (2:ℕ)) _
    rw [pow_add,pow_mul'] at hp
    omega
  have logle : logBudget b ≤ 32*logBudget L := by
    have z := Nat.clog_le_of_le_pow clog
    unfold logBudget; omega
  have sq := Nat.pow_le_pow_left logle 2
  have sub := first_boost_bound b
  have fin := Nat.mul_le_mul_right C lpos
  have h := hC L
  change L+boostBudget (fun m => m*logBudget m) b ≤ _
  nlinarith

end DCH.Kinetic
