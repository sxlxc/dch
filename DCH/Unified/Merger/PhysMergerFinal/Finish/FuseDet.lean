module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Columns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open DCH.Merger PerturbCmp Filter
open scoped Classical
namespace Columns
open Perturb Perturb.Fixed
open scoped Polynomial
set_option maxHeartbeats 1700000

/-- The determinant of the two differences of three affine functions must
vanish if all three graphs pass through a common point. -/
def det (a b c d : ℝ) := a*d - b*c

private theorem near {a b c d e f : ℝ} (good : b ≠ 0 ∨ d ≠ 0) :
    ∀ᶠ η in PositiveLimit, a + b*η^2 + c*η^3 + d*η^4 + e*η^5 + f*η^6 ≠ 0 := by
  let A : ℝ[X] := Polynomial.C a + Polynomial.C b*Polynomial.X^2 +
    Polynomial.C c*Polynomial.X^3 + Polynomial.C d*Polynomial.X^4 +
    Polynomial.C e*Polynomial.X^5 + Polynomial.C f*Polynomial.X^6
  have witness : ∃ t, A.eval t ≠ 0 := by
    by_contra! zero
    have same : A = 0 := Polynomial.funext fun t => by rw [zero,Polynomial.eval_zero]
    rcases good with h|h
    · apply h
      have s := congrArg (fun p : ℝ[X] => p.coeff 2) same
      simpa [A,Polynomial.coeff_C_mul_X_pow] using s
    apply h
    have s := congrArg (fun p : ℝ[X] => p.coeff 4) same
    simpa [A,Polynomial.coeff_C_mul_X_pow] using s
  obtain ⟨_,good⟩ := witness
  simpa [A] using nonzero_near good

theorem det_near (a b c d u v x y l r s t : ℝ)
    (good : det a b x y + det u v c d ≠ 0 ∨ det u v x y ≠ 0) :
    ∀ᶠ η in PositiveLimit,
      det (a + η^2*u + η^3*l) (b + η^2*v + η^3*r)
        (c + η^2*x + η^3*s) (d + η^2*y + η^3*t) ≠ 0 := by
  filter_upwards [near (a:=det a b c d) (c:=det a b s t + det l r c d)
    (e:=det u v s t + det l r x y) (f:=det l r s t) good] with η p
  intro eq
  apply p
  unfold det at eq ⊢
  linear_combination eq

/-- Horizontal displacement of the other lane makes its quadratic lift
independent of any fixed nonzero slope and intercept difference. -/
theorem translate_near (a b p q A B : ℝ) (side : Bool)
    (nz : A ≠ 0 ∨ B ≠ 0) :
    ∀ᶠ v in PositiveLimit,
      let h := if side then v else 0
      let k := if !side then v else 0
      det A (B-h*A) (a+h+(b+h) - (p+k+(q+k))) ((p+k)*(q+k)-(a+h)*(b+h)) ≠ 0 := by
  let m := A*(p*q-a*b) - B*(a+b-p-q)
  let n := (if side then -1 else 1 : ℝ) * (A*(p+q)+2*B)
  let R := Polynomial.C m + Polynomial.C n * Polynomial.X + Polynomial.C A * Polynomial.X^2
  have ex : ∃ t, R.eval t ≠ 0 := by
    by_contra! bad
    have i := bad 0
    have j := bad 1
    have k := bad (-1)
    norm_num [R] at i j k
    have zero : A = 0 := by linarith
    have zero' : n = 0 := by linarith
    have hb := nz.resolve_left (not_not.mpr zero)
    cases side <;> simp [n,zero,hb] at zero'
  obtain ⟨_,good⟩ := ex
  filter_upwards [nonzero_near good] with v non
  dsimp only
  intro eq
  apply non
  simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow]
  cases side <;> simp [m,n,det] at eq ⊢ <;> linear_combination eq

end Columns

end DCH.Unified.Merger.PhysMergerFinal.Finish
