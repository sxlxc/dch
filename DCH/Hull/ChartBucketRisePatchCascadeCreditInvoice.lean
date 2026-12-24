module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditRate
import Mathlib.Tactic

/-! Absorb the credits for both endpoints of each report into a constant multiple of the existing invoice. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise
open IntervalTree Parametric Kinetic BTree Perturb Filter
open Maintenance.SplitCredit
open Sentinels.Symbolic (endpoints Report)
open scoped Classical
variable {c : Config} {idx : Epoch} {ids : List ℕ} {ticket : Point → ℕ} {rs : List Report}

variable {j : ℕ}

private theorem scale {n h r d x y : ℕ} (size : 1≤h) (rate_ : h*r≤d*n)
    (small : x*n≤y) :
    2*x*(65537*(14*h+2))*r≤2*(65537*16)*d*y := by
  calc
    _ ≤ 2*x*(65537*(16*h))*r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = 2*(65537*16)*x*(h*r) := by ring
    _ ≤ 2*(65537*16)*x*(d*n) := Nat.mul_le_mul_left _ rate_
    _ = 2*(65537*16)*d*(x*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ small

theorem invoice_bound (M : ℕ) (big : 256≤c.exponent) (idx : Epoch) (ids : List ℕ)
    (ticket : Point → ℕ) (rs : List Report) :
    (endpoints rs).length*perKey c.exponent*moveRate M c.exponent ≤
      splitFactor M * Renew.allowance M c idx ids ticket rs := by
  rw [ChildEdit.Ancestor.InPlacePort.count_endpoints]
  refine scale (epoch_parameters big).2.2.1 (move_bound M big) ?_
  have price : c.exponent≤(2*M+27)*(20*c.exponent+1)+92 :=
    (show c.exponent≤20*c.exponent+1 by omega).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0<2*M+27)).trans (Nat.le_add_right ..))
  apply le_trans (Nat.mul_le_mul_left rs.length price)
  simp only [Renew.allowance,Stream.cost]
  omega

theorem published_clock (M : ℕ) (large : 256≤c.exponent) :
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c idx η ids ticket rs,
      clock M c (past p (endpoints rs))+
        splitFund M c.exponent (Stream.actual c idx ids ticket rs)≤
      clock M c p.past+splitFund M c.exponent idx+
        splitFactor M * Renew.allowance M c idx ids ticket rs := by
  filter_upwards [funded (idx:=idx) (ids:=ids) (rs:=rs) (ticket:=ticket) M large] with η bound
  intro p
  exact (bound p).trans (Nat.add_le_add_left (invoice_bound M large idx ids ticket rs) _)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise
