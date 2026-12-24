module

public import DCH.Hull.ChartGrowthReset
import Mathlib.Tactic

/-! Pay for the triggering deletion, replay, both allocation lists,
register clearing and all instruction-level branch and loop overhead. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

open Rebuild
namespace Editor
variable (P : Editor X K)

def savings := 9*P.C+13
def allowance := 2*K+40+12*P.C
def rate := 2*P.C+2*P.savings+P.allowance
def balance (e : Epoch) (v : ℕ) := v+P.savings*e.potential

theorem peak (e : Epoch) :
    P.C*(1+e.history)+P.C*(1+e.live) ≤ P.rate*(1+e.live) := by
  have d := Nat.mul_le_mul_left P.C e.density
  have l : 3*P.C ≤ P.rate := by unfold rate savings;omega
  nlinarith only [d,Nat.mul_le_mul_right (1+e.live) l,Nat.zero_le P.C]

theorem reset_price (e : Epoch) (hn : 0<e.live) (trigger : e.rebuildDue) {r}
    (bound : r≤P.C*(1+e.history)) :
    P.rebuildFee (e.live-1) r + 4 ≤ P.allowance + P.savings*e.rebuildCost := by
  let n := e.live-1
  have d : e.history≤2*n+2 := by have := e.density;unfold n;omega
  have sz := bound.trans (Nat.mul_le_mul_left P.C (Nat.add_le_add_left d 1))
  have ln : n ≤ n*logBudget n := Nat.le_mul_of_pos_right _ (Nat.le_add_right 1 _)
  simp only [Epoch.rebuildCost,ite_eq_left trigger]
  change P.rebuildFee n r + 4 ≤ P.allowance + P.savings*(n*logBudget n)
  unfold rebuildFee allowance savings
  nlinarith only [sz,ln,Nat.mul_le_mul_left P.C ln]

private theorem budget (e : Epoch) :
    P.C*logBudget e.history + P.savings*(logBudget e.live+1)+P.allowance ≤
      P.rate*logBudget e.live := by
  have log := (history_bounds e).2
  have pos : 1 ≤ logBudget e.live := Nat.le_add_right 1 _
  have a := Nat.mul_le_mul_left P.C (show logBudget e.history ≤ 2*logBudget e.live by omega)
  have b := Nat.mul_le_mul_left P.savings (show logBudget e.live+1 ≤ 2*logBudget e.live by omega)
  have c : P.allowance ≤ P.allowance*logBudget e.live := Nat.le_mul_of_pos_right _ pos
  unfold rate
  nlinarith only [a,b,c]

theorem price_add (e : Epoch) {a b k} (pay : k+b≤a+P.C*logBudget e.history) :
    k+P.balance e.insert b≤P.balance e a+P.rate*logBudget e.live := by
  have more := Nat.mul_le_mul_left P.savings (insert_credit e)
  rw [Nat.mul_add,Nat.mul_add] at more
  have funds := P.budget e
  rw [Nat.mul_add] at funds
  unfold balance
  omega

theorem price_erase (e : Epoch) (hn : 0<e.live) {a b k cost credit}
    (pay : k+b≤a+P.C*logBudget e.history)
    (extra : cost+credit≤k+b+P.allowance+P.savings*e.rebuildCost) :
    cost+P.balance e.delete credit≤P.balance e a+P.rate*logBudget e.live := by
  have more := Nat.mul_le_mul_left P.savings (delete_credit e hn)
  rw [Nat.mul_add,Nat.mul_add] at more
  have funds := P.budget e
  rw [Nat.mul_add] at funds
  unfold balance
  omega

end Editor

end DCH.Primal.Physical.ChartIndex.Growth
