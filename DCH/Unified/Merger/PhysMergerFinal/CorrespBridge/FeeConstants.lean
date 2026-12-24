module
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.FeesBridge
import Mathlib.Tactic

@[expose] public section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open DisjointCore DisjointCoreBack MergerReplace
open SpineBack (localRate refreshRate)

-- The opaque allowance exposes its defining lower bound.
theorem basePrice_floor : C_core + consumedBudget + 4096 * backRate ≤ basePrice := by
  have distribute (c u r : ℕ) : c + 4096*u + 4096*r = c + 4096*(u+r) := by omega
  rw [consumedBudget,distribute]
  exact (allowance (C_core + 4096 * (unitPrice + rate_sp * treeRate + backRate))).property

/-- Budget the two fixed back passes against the 4096 back-rate units
in the lower bound for `basePrice`. -/
theorem fixedSlack_floor (scale locality : ℕ) :
    C_core + consumedBudget + 4094 * backRate -
      (localRate scale * (1+locality) + backRate * locality) ≤ fixedSlack scale locality := by
  have arithmetic (c r a n : ℕ) :
      c + 4094*r - (a+r*n) = c + 4096*r - (a+r*(2+n)) := by
    rw [Nat.mul_add r,Nat.mul_comm r 2]
    omega
  rw [arithmetic]
  exact Nat.sub_le_sub_right basePrice_floor _

theorem fee_budget_at_unit_scale :
    fixedSlack 1 0 = basePrice - (6 * refreshRate + 2 * backRate) ∧
    consumedSlack 1 1 = consumedBudget - (6 * refreshRate + backRate) := by
  have refresh : localRate 1 = 6 * refreshRate := by
    rw [localRate,Nat.mul_comm]
  constructor
  · unfold fixedSlack
    rw [refresh,show 1+0 = 1 by decide,show 2+0 = 2 by decide,Nat.mul_one,Nat.mul_comm backRate 2]
  · unfold consumedSlack
    rw [refresh,Nat.mul_one]

theorem consumedBudget_floor : 405139456 ≤ consumedBudget := by
  have price : 120 ≤ unitPrice :=
    (Nat.le_add_left _ _).trans (allowance (MergerBands.Update.rate factor + 120)).property
  have oracle : 6 ≤ coreOracleCost := by
    have room := oracle_room
    omega
  have rate : 7 ≤ rate_sp := by unfold rate_sp; omega
  have cap : 1000 ≤ SplitterFast.fastSplitter.C := SplitterFast.cap_min
  have visit := Nat.mul_le_mul rate cap
  have walk : 7070 ≤ I_walk := by
    have room := walk_room
    omega
  have tree : 14113 ≤ treeRate := by
    have room := treeRate_le
    omega
  have product := Nat.mul_le_mul rate tree
  unfold consumedBudget
  omega

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
