module

public import DCH.Lower.Variety
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finsupp.Fintype

/-! An elementary finite root count for the perturbed critical-point system.
Pure powers of the coordinates are reduced using polynomials of smaller total
degree. Interpolation on a finite family of solutions then gives the count. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open MvPolynomial

namespace PowerSystem

variable {ι J : Type} [Fintype ι]

def mon (x : J → ι → ℝ) (a : ι → ℕ) : J → ℝ := fun j => ∏ i, x j i ^ a i

def weight (a : ι → ℕ) : ℕ := ∑ i, a i

def BoxSpan (d : ℕ) (x : J → ι → ℝ) : Submodule ℝ (J → ℝ) :=
  Submodule.span ℝ (Set.range (fun a : ι → Fin d => mon x (fun i => (a i).val)))

theorem eval_expansion (p : MvPolynomial ι ℝ) (x : J → ι → ℝ) :
    (fun j => MvPolynomial.eval (x j) p) =
      ∑ m ∈ p.support, p.coeff m • mon x m := by
  classical
  funext j
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,eval_monomial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mon]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem weight_le_degree {p : MvPolynomial ι ℝ} {m : ι →₀ ℕ} (hm : m ∈ p.support) :
    weight m ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h

theorem mon_mem {d : ℕ} (p : ι → MvPolynomial ι ℝ) (hp : ∀ i, (p i).totalDegree < d)
    (x : J → ι → ℝ) (he : ∀ j i, x j i ^ d = MvPolynomial.eval (x j) (p i)) (a : ι → ℕ) :
    mon x a ∈ BoxSpan d x := by
  classical
  by_cases hall : ∀ i, a i < d
  · exact Submodule.subset_span ⟨fun i => ⟨a i,hall i⟩,rfl⟩
  · push Not at hall
    obtain ⟨i,hi⟩ := hall
    let r := Function.update a i (a i-d)
    let di := Function.update (fun _ : ι => 0) i d
    have ha : a = r+di := by
      funext k
      by_cases hk : k = i
      · subst k; simp [r,di,Nat.sub_add_cancel hi]
      · simp [r,di,Function.update_of_ne hk]
    have hw : weight a = weight r + d := by
      conv_lhs => rw [ha]
      simp [weight,Pi.add_apply,Finset.sum_add_distrib,di,Finset.sum_update_of_mem]
    have hmon (j : J) : mon x a j = mon x r j * x j i ^ d := by
      conv_lhs => rw [ha]
      simp only [mon,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp [di]
      · intro b _ hb; simp [di,Function.update_of_ne hb]
      · simp
    have hbase : (fun j => mon x r j * MvPolynomial.eval (x j) (p i)) =
        ∑ m ∈ (p i).support, (p i).coeff m • mon x (r + m) := by
      funext j
      have heval := congrFun (eval_expansion (p i) x) j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at heval ⊢
      rw [heval,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp [mon,pow_add,Finset.prod_mul_distrib]
      ring
    have heq : mon x a = ∑ m ∈ (p i).support, (p i).coeff m • mon x (r + m) := by
      rw [← hbase]; funext j; rw [hmon,he]
    rw [heq]
    apply Submodule.sum_mem
    intro m hm
    apply Submodule.smul_mem
    exact mon_mem p hp x he (r + m)
termination_by weight a
decreasing_by
  change weight (r + (m : ι → ℕ)) < weight a
  rw [hw]
  have hm' := (weight_le_degree hm).trans_lt (hp i)
  simpa [weight,Pi.add_apply,Finset.sum_add_distrib] using Nat.add_lt_add_left hm' (weight r)

theorem eval_mem {d : ℕ} (p : ι → MvPolynomial ι ℝ) (hp : ∀ i, (p i).totalDegree < d)
    (x : J → ι → ℝ) (he : ∀ j i, x j i ^ d = MvPolynomial.eval (x j) (p i)) (q : MvPolynomial ι ℝ) :
    (fun j => MvPolynomial.eval (x j) q) ∈ BoxSpan d x := by
  rw [eval_expansion]
  exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (mon_mem p hp x he m))

/-- A polynomial that takes value one at x j and zero at all other labelled
points. Its degree can depend arbitrarily on the size of that finite family. -/
theorem interpolation [Fintype J] [DecidableEq J] (x : J → ι → ℝ) (hx : Function.Injective x) (j : J) :
    ∃ q : MvPolynomial ι ℝ, ∀ a, MvPolynomial.eval (x a) q = if a = j then 1 else 0 := by
  classical
  have hs (i : {i : J // i ≠ j}) : ∃ k, x j k ≠ x i k := by
    by_contra! h
    exact i.property (hx (funext h)).symm
  choose k hk using hs
  let factor (i : {i : J // i ≠ j}) : MvPolynomial ι ℝ :=
    C ((x j (k i)-x i (k i))⁻¹) * (X (k i)-C (x i (k i)))
  refine ⟨∏ i, factor i,fun a => ?_⟩
  rw [MvPolynomial.eval_prod]
  by_cases ha : a = j
  · subst a; simp [factor,sub_ne_zero.mpr (hk _)]
  · simp only [ha,ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨a,ha⟩) (by simp [factor])

/-- Bézout count for systems with independent pure leading powers. -/
theorem card_le [Fintype J] {d : ℕ} (p : ι → MvPolynomial ι ℝ) (hp : ∀ i, (p i).totalDegree < d)
    (x : J → ι → ℝ) (hx : Function.Injective x)
    (he : ∀ j i, x j i ^ d = MvPolynomial.eval (x j) (p i)) :
    Fintype.card J ≤ d^Fintype.card ι := by
  classical
  have ht : BoxSpan d x = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro f
    rw [← Finset.univ_sum_single f]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨q,hq⟩ := interpolation x hx j
    have hv := (BoxSpan d x).smul_mem (f j) (eval_mem p hp x he q)
    convert hv using 1
    funext a
    by_cases ha : a = j <;> simp [hq,ha]
  simpa using finrank_le_of_span_eq_top (R := ℝ) ht

end PowerSystem
end DCH.Lower
