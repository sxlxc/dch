module

public import DCH.Kinetic.InsertCredit

/-! Substitution of the actual degree, tournament height, and secondary
history cap into the per-operation insertion and deletion bounds. -/

@[expose] public section

namespace DCH.Kinetic

def epochHeight (j : ℕ) := Nat.clog 2 (blockCap j)
def rankBudget (j : ℕ) := 1+(j+1)/degreeLog j

theorem epoch_scales {j : ℕ} (large : 256 ≤ j) :
    1 ≤ degreeLog j ∧ epochHeight j ≤ 4*(degreeLog j+1) ∧
      logBudget (2*blockCap j) ≤ 8*(degreeLog j+1) ∧
      (degreeLog j+1)*(rankBudget j+1) ≤ 6*j ∧ degree j ≤ j := by
  let l := Nat.log 2 j
  let p := degreeLog j
  have main := (epoch_blocks (n := 0) large (Nat.zero_le _)).2.2
  have cap : blockCap j ≤ j^2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans main
  have jl : j < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have low : 8 ≤ l := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have eq : l=p+3 := by dsimp [p,degreeLog,l]; omega
  have lg : 2*blockCap j+1 ≤ 2^(2*(l+1)+1) := by
    rw [pow_succ,pow_mul']; nlinarith [Nat.pow_le_pow_left (show j+1 ≤ 2^(l+1) from jl) 2]
  have hh : blockCap j ≤ 2^(2*(l+1)) := by rw [pow_mul']; exact cap.trans (Nat.pow_le_pow_left jl.le 2)
  have hht := Nat.clog_le_of_le_pow hh
  have hal := Nat.clog_le_of_le_pow lg
  have lp : 1 ≤ p := by omega
  have pj : p ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self _ _)
  have dd := Nat.div_mul_le_self (j+1) p
  have r : p+1 ≤ 2*p := by omega
  have cross := Nat.mul_le_mul_right ((j+1)/p) r
  have dcap : degree j ≤ j := (Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ l by omega)).trans
    (Nat.pow_log_le_self 2 (by omega))
  change 1 ≤ p ∧ epochHeight j ≤ 4*(p+1) ∧ _ ≤ 8*(p+1) ∧ (p+1)*(1+(j+1)/p+1) ≤ 6*j ∧ _
  unfold epochHeight logBudget
  exact ⟨lp,by omega,by omega,by nlinarith,dcap⟩

theorem epoch_insert_budget {K H D} (P : Primary K) (A : Instance H D) {j : ℕ} (large : 256 ≤ j) :
    let B := blockCap j
    let h := epochHeight j
    let p := degreeLog j
    (joinUnit P p + issue P A h B)*(rankBudget j+1) + degree j+P.factor+2 ≤
      (2500*(A.factor+P.factor+1))*j := by
  let B := blockCap j
  let h := epochHeight j
  let p := degreeLog j
  obtain ⟨hp,ht,hl,hr,hd⟩ := epoch_scales large
  change h ≤ 4*(p+1) at ht
  change logBudget (2*B) ≤ 8*(p+1) at hl
  change (p+1)*(rankBudget j+1) ≤ 6*j at hr
  have factor := Nat.mul_le_mul_left A.factor hl
  have up : joinUnit P p + issue P A h B ≤ 400*(A.factor+P.factor+1)*(p+1) := by
    unfold joinUnit issue scanUnit storeCharge
    nlinarith [Nat.zero_le (p*P.factor),Nat.zero_le (p*A.factor)]
  have total := (Nat.mul_le_mul_right (rankBudget j+1) up).trans_eq (Nat.mul_assoc ..)
  have treat := Nat.mul_le_mul_left (400*(A.factor+P.factor+1)) hr
  have ut := Nat.mul_le_mul_left P.factor (show 1 ≤ j by omega)
  change (joinUnit P p + issue P A h B)*(rankBudget j+1) + degree j+P.factor+2 ≤ _
  nlinarith

end DCH.Kinetic
