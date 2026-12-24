module

public import DCH.Lower.PowerSystem
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Polynomial critical equations for a coercive perturbation. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open MvPolynomial Filter Set

namespace PowerSystem

variable {ι : Type} [Fintype ι]

theorem partial_degree (p : MvPolynomial ι ℝ) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have hl := weight_le_degree hm
  apply le_trans _ hl
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _

omit [Fintype ι] in
theorem derivAlong [DecidableEq ι] (p : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => MvPolynomial.eval (Function.update x i t) p)
      (MvPolynomial.eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [pderiv_C] using hasDerivAt_const (x i) r
  | add p q dp dq => simpa using dp.fun_add dq
  | mul_X p j dp =>
    have upd : Function.update x i (x i) = x := by simp
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul,upd,add_comm,mul_comm] using dp.fun_mul (hasDerivAt_id (x i))
    · simpa [pderiv_mul,h,Function.update_of_ne h,upd,mul_comm] using dp.fun_mul (hasDerivAt_const (x i) (x j))

/-- Positive coercive penalty. Each coordinate controls its own sixth power. -/
def penalty (x : ι → ℝ) := ∑ i, (x i)^6

theorem penalty_nonneg (x : ι → ℝ) : 0 ≤ penalty x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem coordinate_le_penalty (x : ι → ℝ) (i : ι) : (x i)^6 ≤ penalty x :=
  Finset.single_le_sum (f := fun j => x j ^ 6) (fun _ _ => by positivity) (Finset.mem_univ i)

def squares (P : List (MvPolynomial ι ℝ)) : MvPolynomial ι ℝ := (P.map (· ^ 2)).sum

omit [Fintype ι] in
theorem eval_squares (P : List (MvPolynomial ι ℝ)) (x : ι → ℝ) :
    0 ≤ MvPolynomial.eval x (squares P) ∧
    (MvPolynomial.eval x (squares P) = 0 ↔ ∀ p ∈ P, MvPolynomial.eval x p = 0) := by
  induction P with
  | nil => simp [squares]
  | cons p ps ih =>
    simp only [squares,List.map_cons,List.sum_cons,map_add,map_pow] at ih ⊢
    constructor
    · linarith [sq_nonneg (MvPolynomial.eval x p),ih.1]
    · rw [List.forall_mem_cons,← ih.2]
      constructor
      · intro h
        have he : MvPolynomial.eval x p ^ 2 = 0 := by linarith [sq_nonneg (MvPolynomial.eval x p),ih.1]
        simp_all
      · rintro ⟨h₁,h₂⟩; simp [h₁,h₂]

omit [Fintype ι] in
theorem squares_degree (P : List (MvPolynomial ι ℝ)) (hp : ∀ p ∈ P, p.totalDegree ≤ 2) :
    (squares P).totalDegree ≤ 4 := by
  induction P with
  | nil => simp [squares]
  | cons p ps ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hp
    apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_pow _ _).trans (by omega)) (ih ht)

def objective (p : MvPolynomial ι ℝ) (ε : ℝ) (x : ι → ℝ) := MvPolynomial.eval x p + ε*penalty x

def criticalPoly (p : MvPolynomial ι ℝ) (ε : ℝ) (i : ι) := C (-(6*ε)⁻¹) * pderiv i p

theorem critical_degree (p : MvPolynomial ι ℝ) (ε : ℝ) (hp : p.totalDegree ≤ 4) (i : ι) :
    (criticalPoly p ε i).totalDegree < 5 := by
  have h := totalDegree_mul (C (-(6*ε)⁻¹)) (pderiv i p)
  simp only [totalDegree_C,zero_add] at h
  exact lt_of_le_of_lt (h.trans (partial_degree _ _)) (by omega : p.totalDegree < 5)

theorem localMin_critical (p : MvPolynomial ι ℝ) {ε : ℝ} (he : 0 < ε) {x : ι → ℝ}
    (hmin : IsLocalMin (objective p ε) x) (i : ι) :
    x i ^ 5 = MvPolynomial.eval x (criticalPoly p ε i) := by
  classical
  let curve (t : ℝ) := Function.update x i t
  have hcurve : Continuous curve := by
    unfold curve
    fun_prop
  have hpre : IsLocalMin (objective p ε) (curve (x i)) := by simpa [curve] using hmin
  have hlocal := hpre.comp_continuous hcurve.continuousAt
  have d (j : ι) : HasDerivAt (fun t => (curve t j)^6)
      (if j=i then 6*(x i)^5 else 0) (x i) := by
    by_cases h : j=i
    · subst j; simpa [curve] using (hasDerivAt_id (x i)).fun_pow 6
    · simpa [curve,Function.update_of_ne h,h] using hasDerivAt_const (x i) ((x j)^6)
  have hd := (derivAlong p x i).add ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => d j)).const_mul ε)
  have hz := hlocal.hasDerivAt_eq_zero hd
  simp at hz
  simp [criticalPoly]
  field_simp
  linarith

end PowerSystem
end DCH.Lower
