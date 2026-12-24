module

public import DCH.IntervalTree.CachedRoot
public import DCH.IntervalTree.EpochCapacity
import Mathlib.Tactic

/-! The product of the page-search cost and tree height is logarithmic in
the epoch capacity. The bounds allow up to 32 fresh endpoint occurrences
per historical insertion in an epoch of capacity 2^(j+1). -/

@[expose] public section
namespace DCH.IntervalTree
open Kinetic
open BTree.Cached

theorem epoch_logs {j n : ℕ} (hj : 256 ≤ j) (hn : n ≤ 2^(j+6)) :
    5 ≤ degreeLog j ∧ Nat.clog 2 (2*degree j) = degreeLog j+1 ∧
    (Nat.log (degree j) n+2)*degreeLog j ≤ 4*j ∧ logBudget (j^4) ≤ 9*degreeLog j := by
  have hl : 8 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hp : degreeLog j + 3 = Nat.log 2 j := by unfold degreeLog; omega
  have h5 : 5 ≤ degreeLog j := by omega
  have hlog := Nat.log_mono_right (b := degree j) hn
  simp only [degree,Nat.log_pow_left,Nat.log_pow (by decide : 1<2)] at hlog
  have hdiv := Nat.div_mul_le_self (j+6) (degreeLog j)
  have base := Nat.mul_le_mul_right (degreeLog j) hlog
  have hrad : Nat.log 2 j < j := Nat.log_lt_self 2 (by omega : j ≠ 0)
  have small := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  have clog : Nat.clog 2 (j+1) ≤ Nat.log 2 j+1 := Nat.clog_le_of_le_pow small
  have lp := Parametric.logBudget_power j 4
  refine ⟨h5,?_,?_,?_⟩
  · rw [degree,←pow_succ',Nat.clog_pow _ _ (by decide)]
  · simp only [degree,Nat.log_pow_left,Nat.add_mul]; omega
  · unfold logBudget at *; omega

theorem epoch_endpoint_work {j : ℕ} (hj : 256 ≤ j) (xs : List ℝ) (hn : xs.length ≤ 2^(j+6)) :
    (Root.run (degree j) xs).time ≤ xs.length*(100*j) := by
  have ⟨lb,hg,_,_,_⟩ := epoch_parameters hj
  have ⟨h5,clog,depth,_⟩ := epoch_logs hj hn
  have priced := Nat.mul_le_mul_left (Nat.log (degree j) xs.length+2)
    (show levelPrice (degree j) ≤ 12*degreeLog j by unfold levelPrice; rw [clog]; omega)
  apply (Root.run_cost lb xs).trans
  apply Nat.mul_le_mul_left
  unfold scanPrice
  nlinarith

/-- A descent invokes one secondary query per B-tree node. The logarithm
of the allowed historical size is absorbed by the real degree of the
routing pages, including additive constants at the root. -/
theorem epoch_query_work {j n : ℕ} (hj : 256 ≤ j) (hn : n ≤ 2^(j+6)) (factor : ℕ) :
    (Nat.log (degree j) n+2)*BTree.levelCost (degree j) (factor*logBudget (j^4))+1 ≤
      (36*factor+13)*j := by
  obtain ⟨h5,clog,depth,budget⟩ := epoch_logs hj hn
  have price : BTree.levelCost (degree j) (factor*logBudget (j^4)) ≤ (9*factor+3)*degreeLog j := by
    unfold BTree.levelCost
    rw [clog]; nlinarith [Nat.mul_le_mul_left factor budget]
  have a := Nat.mul_le_mul_left (Nat.log (degree j) n+2) price
  have b := Nat.mul_le_mul_left (9*factor+3) depth
  nlinarith

end DCH.IntervalTree
