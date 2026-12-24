module

public import DCH.Perturb.Generic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic

/-! An online choice of the higher order displacement. Give successive
records exponents 3, 3b, 3b², … . All previously assigned exponents stay
fixed. A nonzero incidence polynomial of degree less than b remains nonzero:
its monomials have distinct leading degrees after substitution. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Set Filter
open scoped Polynomial Topology Classical

private def radix (b n : ℕ) (d : ℕ → ℕ) := ∑ i ∈ Finset.range n, d i * b^i

private theorem radix_succ (b n : ℕ) (d : ℕ → ℕ) :
    radix b (n+1) d = d 0 + radix b n (fun i => d (i+1)) * b := by
  rw [radix,Finset.sum_range_succ']
  simp [radix,Finset.sum_mul,pow_succ,Nat.mul_assoc,Nat.add_comm]

private theorem radix_injective {b : ℕ} (hb : 0 < b) (n : ℕ) (d e : ℕ → ℕ)
    (hd : ∀ i < n, d i < b) (he : ∀ i < n, e i < b)
    (eq : radix b n d = radix b n e) : ∀ i < n, d i = e i := by
  induction n generalizing d e with
  | zero => omega
  | succ n ih =>
    rw [radix_succ,radix_succ] at eq
    have same := congrArg (· % b) eq
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hd 0 (by omega)),
      Nat.mod_eq_of_lt (he 0 (by omega))] at same
    rw [same] at eq
    have tail := Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel eq)
    rintro (_ | i) hi
    · exact same
    · exact ih _ _ (fun j h => hd (j+1) (by omega)) (fun j h => he (j+1) (by omega))
        tail i (by omega)

private def weight {ι : Type*} (b : ℕ) (tag : ι → ℕ) (m : ι →₀ ℕ) :=
  m.sum fun a e => e * b^(tag a)

private theorem weight_injective {ι : Type*} [Nonempty ι] {b : ℕ} (hb : 0 < b)
    (U : Finset ι) (tag : ι → ℕ) (unique : InjOn tag (↑U : Set ι))
    {m s : ι →₀ ℕ} (hm : m.support ⊆ U) (hs : s.support ⊆ U)
    (md : ∀ p, m p < b) (sd : ∀ p, s p < b)
    (eq : weight b tag m = weight b tag s) : m = s := by
  classical
  let tags := U.image tag
  let N := U.sup tag + 1
  have bounded : tags ⊆ Finset.range N := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
  let digit := fun (f : ι →₀ ℕ) (i : ℕ) =>
    if i ∈ tags then f (Function.invFunOn tag U i) else 0
  have read (f : ι →₀ ℕ) {p : ι} (hp : p ∈ U) : digit f (tag p) = f p := by
    have mem : tag p ∈ tags := Finset.mem_image_of_mem tag hp
    simp only [digit,mem,ite_true,unique.leftInvOn_invFunOn hp]
  have encode (f : ι →₀ ℕ) (hf : f.support ⊆ U) : weight b tag f = radix b N (digit f) := by
    calc
      _ = ∑ p ∈ U, f p * b^(tag p) := f.sum_of_support_subset hf _ (by simp)
      _ = ∑ i ∈ tags, digit f i * b^i := by
        rw [Finset.sum_image unique]
        exact Finset.sum_congr rfl fun p hp => by rw [read f hp]
      _ = _ := Finset.sum_subset bounded fun i _ hi => by simp [digit,hi]
  have small {f : ι →₀ ℕ} (h : ∀ p, f p < b) (i : ℕ) : digit f i < b := by
    dsimp [digit]; split
    · apply h
    · exact hb
  have digits := radix_injective hb N _ _ (fun i _ => small md i) (fun i _ => small sd i)
    ((encode m hm).symm.trans (eq.trans (encode s hs)))
  ext p
  by_cases hp : p ∈ U
  · simpa only [read _ hp] using digits (tag p)
      (Finset.mem_range.mp (bounded (Finset.mem_image_of_mem _ hp)))
  · exact (Finsupp.notMem_support_iff.mp (fun h => hp (hm h))).trans
      (Finsupp.notMem_support_iff.mp (fun h => hp (hs h))).symm

/-- The fresh-exponent counter can be kept as a single exact scalar and
multiplied by b once per inserted record. The exponent only participates in
additions and comparisons when evaluating sparse polynomials. -/
def serialExponent (b i : ℕ) := 3*b^i

@[simp] theorem serialExponent_succ (b i : ℕ) :
    serialExponent b (i+1) = serialExponent b i * b := by simp [serialExponent,pow_succ,mul_assoc]

def serialHeight (b : ℕ) (tag : Point → ℕ) (p : Point) : ℝ[X] :=
  Polynomial.C p.2 + Polynomial.C (p.1^2)*Polynomial.X^2 + Polynomial.X^(serialExponent b (tag p))

private theorem exponent_gt_two (b i : ℕ) (hb : 0 < b) : 2 < serialExponent b i := by
  have hh : 0 < b^i := pow_pos hb _
  unfold serialExponent
  omega

theorem serialHeight_degree (b : ℕ) (hb : 0 < b) (tag : Point → ℕ) (p : Point) :
    (serialHeight b tag p).natDegree = serialExponent b (tag p) := by
  have h := Polynomial.natDegree_add_le (Polynomial.C p.2) (Polynomial.C (p.1^2)*Polynomial.X^2)
  have hc := Polynomial.natDegree_mul_le (p := Polynomial.C (p.1^2)) (q := (Polynomial.X^2 : ℝ[X]))
  simp only [Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add,Nat.zero_max] at h hc
  unfold serialHeight
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_X_pow]
  simpa using (h.trans hc).trans_lt (exponent_gt_two b _ hb)

theorem serial_nonzero {P : MvPolynomial Point ℝ} (hn : P ≠ 0)
    {b : ℕ} (hd : P.totalDegree < b) (tag : Point → ℕ)
    (ht : InjOn tag (↑P.vars : Set Point)) :
    MvPolynomial.eval₂Hom Polynomial.C (serialHeight b tag) P ≠ 0 := by
  classical
  let F := MvPolynomial.eval₂Hom Polynomial.C (serialHeight b tag)
  let term := fun m => F (MvPolynomial.monomial m (P.coeff m))
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hd
  have nonzero (p : Point) : serialHeight b tag p ≠ 0 := by
    intro h
    have he := serialHeight_degree b hb tag p
    rw [h,Polynomial.natDegree_zero] at he
    have hp := exponent_gt_two b (tag p) hb
    omega
  have term_nz {m} (hm : m ∈ P.support) : term m ≠ 0 := by
    simp only [term,F,MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm))
      (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (nonzero p))
  have deg {m} (hm : m ∈ P.support) : (term m).natDegree = weight b tag m * 3 := by
    simp only [term,F,MvPolynomial.eval₂Hom_monomial,Finsupp.prod,
      Polynomial.natDegree_C_mul (MvPolynomial.mem_support_iff.mp hm)]
    rw [Polynomial.natDegree_prod _ _ (fun p _ => pow_ne_zero _ (nonzero p))]
    simp [weight,Finsupp.sum,Polynomial.natDegree_pow,serialHeight_degree _ hb,
      serialExponent,Finset.sum_mul,Nat.mul_comm 3 _,Nat.mul_assoc]
  have sub {m} (hm : m ∈ P.support) : m.support ⊆ P.vars :=
    fun p hp => (MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨m,hm,hp⟩
  have small {m} (hm : m ∈ P.support) (p : Point) : m p < b :=
    (MvPolynomial.degreeOf_le_iff.mp (P.degreeOf_le_totalDegree p) m hm).trans_lt hd
  have sep {m s} (hm : m ∈ P.support) (hs : s ∈ P.support) (ne : m ≠ s) :
      (term m).degree ≠ (term s).degree := by
    rw [Polynomial.degree_eq_natDegree (term_nz hm),Polynomial.degree_eq_natDegree (term_nz hs),deg hm,deg hs]
    exact fun h => ne (weight_injective hb _ tag ht (sub hm) (sub hs) (small hm) (small hs)
      (by exact_mod_cast (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (WithBot.coe_injective h))))
  have heq : F P = ∑ m ∈ P.support, term m := by
    conv_lhs => rw [P.as_sum,map_sum]
  obtain ⟨m,hm⟩ : P.support.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using hn
  intro hz
  have hdeg := Polynomial.degree_sum_eq_of_disjoint term P.support (fun a ha s hs ne => sep ha.1 hs.1 ne)
  rw [← heq,hz,Polynomial.degree_zero] at hdeg
  have bad : (term m).degree ≤ ⊥ := (Finset.le_sup (f := fun i => (term i).degree) hm).trans hdeg.ge
  exact term_nz hm (Polynomial.degree_eq_bot.mp (le_bot_iff.mp bad))

end DCH.Perturb
