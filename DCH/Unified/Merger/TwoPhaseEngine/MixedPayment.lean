module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Mixed
open Dispatch Phase
open MergerCharges (TreeBill)
variable {start s : State} {xs tail done : List SiteData} {z : SiteData}
  {tested picked rays picks limit : ℕ} {b : Phase.Queue}

structure Ledger (xs : List SiteData) (res : Phase.Queue) (k : ℕ) : Prop where
  paid : ∃ ops, TreeBill.Trace (archiveReserve xs) (archiveReserve res.done) ops ∧
    (∀ op ∈ ops, op.2 = price) ∧ ops.length ≤ 5*xs.length + 10*res.picked ∧
    k ≤ (ops.map Prod.fst).sum + C_slice*res.tested + 1

private theorem five : unscaled*5 ≤ C_tp := by
  unfold unscaled C_tp pickPrice Phase.rate;omega

private theorem ten : unscaled*10 + extra_core ≤ C_tp := by
  unfold unscaled C_tp pickPrice Phase.rate;omega

theorem payment {res : Phase.Queue} {k ops} (paid : Paid (input xs) res k ops)
    (emp : res.todo = []) :
    Ledger xs res k ∧
    k + archiveReserve res.done + extra_core * res.picked ≤
      archiveReserve xs + C_tp * (1 + xs.length + res.tested + res.picked) := by
  have tr := paid.trace
  have cost := paid.cost
  have sum := paid.sum
  have calls := paid.calls
  have startHeld : held (input xs) = archiveReserve xs := rfl
  have endHeld : held res = archiveReserve res.done := by
    rw [held,emp,show archiveReserve [] = 0 from rfl,Nat.zero_add]
  rw [startHeld,endHeld] at tr sum
  simp only [input,Nat.mul_zero,Nat.add_zero] at calls cost
  have length : ops.length ≤ 5*xs.length + 10*res.picked :=
    (Nat.le_add_right ..).trans (calls.trans (Nat.add_le_add_right (rank_le xs) _))
  refine ⟨⟨ops,tr,paid.fees,length,cost⟩,?_⟩
  have total := Nat.mul_le_mul_left unscaled length
  have m := Nat.mul_le_mul_right xs.length five
  have x := Nat.mul_le_mul_right res.tested (show C_slice ≤ C_tp by unfold C_tp;omega)
  have y := Nat.mul_le_mul_right res.picked ten
  have one : 1 ≤ C_tp := by unfold C_tp;omega
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at total m y ⊢
  omega

end Mixed

end DCH.Unified.Merger.TwoPhaseEngine
