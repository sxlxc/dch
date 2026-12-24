module

public import DCH.Perturb
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! Simultaneous avoidance of a finite family of nonzero incidence
polynomials by a single convex lift. For specified input records the heights
are cubic in η. This is a finite-universe construction. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Set Filter
open scoped Topology Polynomial

def cubic (weight : Point → ℝ) (p : Point) : ℝ[X] :=
  Polynomial.C p.2 + Polynomial.X^2 * Polynomial.C (p.1^2) +
  Polynomial.X^3 * Polynomial.C (weight p)

theorem eval_cubic (w : Point → ℝ) (η : ℝ) (p : Point) :
    (cubic w p).eval η = (lift (fun a s => s*w a) η p).2 := by
  simp [cubic,lift]
  ring

theorem eval_assignment (v : Point → ℝ[X]) (η : ℝ) (P : MvPolynomial Point ℝ) :
    ((MvPolynomial.eval₂Hom Polynomial.C v) P).eval η =
      MvPolynomial.eval (fun p => (v p).eval η) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,Polynomial.eval_add,ha,hb]
  | mul_X a p ha => simp only [map_mul,Polynomial.eval_mul,ha]; simp

/-- `constraints` can encode any incidences whose determinant is a nonzero
polynomial in the freely assigned input heights with the abscissas fixed.
The same coefficient is used for each occurrence of a given input. -/
theorem generic_lift (constraints : Finset (MvPolynomial Point ℝ))
    (hn : ∀ P ∈ constraints, P ≠ 0) :
    ∃ w : Point → ℝ,
      (∀ p, Tendsto (fun η => η*w p) PositiveLimit (𝓝 0)) ∧
      ∀ᶠ η in PositiveLimit, ∀ P ∈ constraints,
        MvPolynomial.eval (fun p => (lift (fun a t => t*w a) η p).2) P ≠ 0 := by
  classical
  have hprod : constraints.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  obtain ⟨v,hv⟩ : ∃ v : Point → ℝ, MvPolynomial.eval v (constraints.prod id) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun v => by rw [h v,map_zero])
  let w := fun p : Point => v p - p.2 - p.1^2
  refine ⟨w,fun p => ?_, (eventually_all_finset constraints).mpr fun P hP => ?_⟩
  · have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hη.mul_const (w p)
  · have hpoly : (MvPolynomial.eval₂Hom Polynomial.C (cubic w)) P ≠ 0 := by
      intro he
      have hz := eval_assignment (cubic w) 1 P
      rw [he,Polynomial.eval_zero] at hz
      have h₁ (p : Point) : (cubic w p).eval 1 = v p := by simp [cubic,w]
      simp only [h₁] at hz
      apply hv
      rw [map_prod]
      exact Finset.prod_eq_zero hP hz.symm
    have hf : PositiveLimit ≤ (cofinite : Filter ℝ) :=
      (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)).trans (nhdsNE_le_cofinite _)
    filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite hpoly).filter_mono hf] with η het
    simpa only [eval_assignment,eval_cubic] using het

end DCH.Perturb
