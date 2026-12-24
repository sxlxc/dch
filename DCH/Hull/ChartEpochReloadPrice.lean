module

public import DCH.Hull.ChartEpochSeed
import Mathlib.Tactic

/-! The two heaps coexist during a local growth step. The time bound
counts the setup, loop iterations, and one release per old record. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Stages
open PointerMachine HeapFrame Parametric

variable {K : ℕ} {S : ℕ → Type}

theorem coexist (P : Stages S K) {j} {old frame : Rows 6}
    (size : old.keys.card≤P.room j) :
    P.room (j+1)+(old ∪ frame : Rows 6).keys.card≤P.assembled.room j+frame.keys.card := by
  have union : (old ∪ frame : Rows 6).keys.card≤old.keys.card+frame.keys.card := by
    rw [Finmap.keys_union]
    exact Finset.card_union_le ..
  have split : P.room (j+1)+P.room j ≤ P.assembled.room j := by
    change P.cells*(1+2^(j+1+1))+P.cells*(1+2^(j+1))≤3*P.cells*(1+2^(j+1))
    rw [pow_succ 2 (j+1)]
    nlinarith only [Nat.zero_le P.cells]
  omega

theorem reload_price (P : Stages S K) {j card r setup work cr x y opening replayTime total : ℕ}
    (length : card≤2^(j+1)) (records : r≤P.room j)
    (start : setup+x≤cr+P.multiplier*opening+P.load*loadSize j)
    (loop : work+y≤x+P.multiplier*replayTime+card*(P.slack*(j+1+1)+13)+1)
    (cost : opening+replayTime≤total) :
    setup+1+(8+1+(work+1+(4*r+3)))+y≤cr+P.multiplier*total+P.assembled.load*loadSize j := by
  have count : card*(j+1+1)≤loadSize j :=
    (Nat.mul_le_mul_right _ length).trans (by unfold loadSize;omega)
  have small : card+1≤loadSize j := by unfold loadSize;omega
  have entries := Nat.mul_le_mul_left P.slack count
  have mem : r≤P.cells*loadSize j := records.trans (Nat.mul_le_mul_left _ (by
    unfold loadSize;omega))
  have charge := Nat.mul_le_mul_left P.multiplier cost
  rw [Nat.mul_add] at charge
  rw [Nat.mul_add, Nat.mul_left_comm] at loop
  change _≤_+(P.load+P.slack+4*P.cells+40)*loadSize j
  simp only [Nat.add_mul,Nat.mul_assoc 4]
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Stages
