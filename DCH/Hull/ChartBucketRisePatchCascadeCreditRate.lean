module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditFund
import Mathlib.Tactic

/-! The certificate for root growth costs at most a quartic polynomial per epoch. All other work costs a linear function of the exponent per endpoint. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise
open IntervalTree Parametric Kinetic BTree Perturb Filter
open Maintenance.SplitCredit
open Sentinels.Symbolic (endpoints Report)
open scoped Classical
variable {c : Config} {idx : Epoch} {ids : List ℕ} {ticket : Point → ℕ} {rs : List Report}

variable {j : ℕ}

def moveFactor (M : ℕ) := Split.unit M+148+2*(27*(Incremental.TrackedChain.rate+11)+404)
def splitFactor (M : ℕ) := 2*(65537*16)*moveFactor M

private theorem arithmetic {x n a z m : ℕ} (size : x≤n) (cap : x*m≤27*n) :
    x*(a+148+2*(z*m+0+208+196))≤(a+148+2*(27*z+404))*n := by
  have a₁ := Nat.mul_le_mul_left a size
  have b₁ := Nat.mul_le_mul_left z cap
  ring_nf at a₁ b₁ ⊢
  omega

set_option maxRecDepth 4096 in
theorem move_bound (M : ℕ) (big : 256≤j) :
    chunkSize j * moveRate M j ≤ moveFactor M * j := by
  have size := (epoch_parameters big).2.2.2.1
  have l : degreeLog j≤j := by
    unfold degreeLog;have := Nat.log_lt_self 2 (show j≠0 by omega);omega
  have div := Nat.div_mul_le_self (j+1) (degreeLog j)
  have product : chunkSize j*degreeLog j≤3*j := by
    rw [chunkSize,Nat.add_mul,one_mul];omega
  have logs := (epoch_logs (n:=0) big (Nat.zero_le _)).2.2.2
  have cap : chunkSize j*logBudget (j^4)≤27*j := by
    have step := Nat.mul_le_mul_left (chunkSize j) logs
    rw [mul_left_comm] at step
    omega
  exact arithmetic (a:=Split.unit M) (z:=Incremental.TrackedChain.rate+11) size cap

theorem initial_bound (M : ℕ) (big : 256≤j) (empty : idx.tree.root=.empty) :
    splitFund M j idx≤16*moveFactor M*j^4 := by
  have few : blockCap j≤j^2 := by
    have p := (epoch_blocks (n:=0) big (Nat.zero_le _)).2.2
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans p
  rw [splitFund,balance,empty]
  simp only [remaining,Sentinels.Symbolic.Root.real,Addressed.Root.forget,Cached.Root.keys,
    List.length_nil,zero_mul,add_zero,spent,Maintenance.SplitCredit.weight,Cached.Root.reserve,Cached.Root.height,
    mul_zero,Nat.sub_zero]
  calc
    _ = 16*j*blockCap j*(chunkSize j*moveRate M j) := by unfold Maintenance.SplitCredit.initial;ring
    _ ≤ 16*j*j^2*(moveFactor M*j) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ few) (move_bound M big)
    _ = _ := by ring

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise
