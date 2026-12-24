module

public import DCH.Perturb.Generic
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-! Costed comparison at a positive infinitesimal. Coefficients are stored
in increasing degree order. The input list is the polynomial representation,
so taking its tail follows a pointer without dividing a polynomial. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Filter
open scoped Topology Polynomial

def evalCoeffs : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: rest, η => a + η * evalCoeffs rest η

/-- Inspect at most two scalar signs per cell. Return the sign and the
actual number of scalar tests. -/
def compareCoeffs : List ℝ → Ordering × ℕ
  | [] => (.eq,0)
  | a :: rest =>
    if a < 0 then (.lt,1)
    else if 0 < a then (.gt,2)
    else let (c,n) := compareCoeffs rest; (c,n+2)

def HasSign : Ordering → ℝ → Prop
  | .eq, v => v = 0
  | .lt, v => v < 0
  | .gt, v => 0 < v

theorem compareCoeffs_cost (L : List ℝ) : (compareCoeffs L).2 ≤ 2*L.length := by
  induction L with
  | nil => simp [compareCoeffs]
  | cons a rest ih =>
    simp only [compareCoeffs,List.length_cons]
    split
    · omega
    split <;> omega

theorem evalCoeffs_continuous (L : List ℝ) : Continuous (evalCoeffs L) := by
  induction L with
  | nil => exact continuous_const
  | cons a rest ih => exact continuous_const.add (continuous_id.mul ih)

theorem compareCoeffs_sound (L : List ℝ) :
    ∀ᶠ η in PositiveLimit, HasSign (compareCoeffs L).1 (evalCoeffs L η) := by
  induction L with
  | nil => simp [evalCoeffs,compareCoeffs,HasSign]
  | cons a rest ih =>
    have h : Tendsto (evalCoeffs (a::rest)) PositiveLimit (𝓝 a) := by
      simpa [evalCoeffs] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) ((evalCoeffs_continuous (a::rest)).tendsto 0))
    by_cases hneg : a < 0
    · simpa [compareCoeffs,hneg,HasSign] using h.eventually_lt_const hneg
    by_cases hpos : 0 < a
    · simpa [compareCoeffs,hneg,hpos,HasSign] using h.eventually_const_lt hpos
    have ha : a = 0 := by linarith
    subst a
    filter_upwards [ih,(eventually_mem_nhdsWithin : ∀ᶠ η in PositiveLimit, 0 < η)] with η hi hp
    simp only [compareCoeffs,lt_self_iff_false,↓reduceIte,evalCoeffs,zero_add]
    cases hsign : (compareCoeffs rest).1 <;> simp [hsign,HasSign] at hi ⊢
    · exact mul_neg_of_pos_of_neg hp hi
    · exact Or.inr hi
    · exact mul_pos hp hi

/-- Coefficients of a polynomial, padded to a fixed upper degree.
This maps the algebraic description of a predicate into the list representation. -/
def coefficients : ℕ → ℝ[X] → List ℝ
  | 0, _ => []
  | n+1, p => p.coeff 0 :: coefficients n p.divX

@[simp] theorem coefficients_length (n : ℕ) (p : ℝ[X]) : (coefficients n p).length = n := by
  induction n generalizing p <;> simp [coefficients, *]

theorem coefficients_sound {n : ℕ} (p : ℝ[X]) (hd : p.degree < n) (η : ℝ) :
    evalCoeffs (coefficients n p) η = p.eval η := by
  induction n generalizing p with
  | zero =>
    have hz : p = 0 := by_contra fun hn => by rw [Polynomial.degree_eq_natDegree hn] at hd; norm_cast at hd
    simp [hz,coefficients,evalCoeffs]
  | succ n ih =>
    have hd' : p.divX.degree < n := by
      by_cases hn : n = 0
      · subst n
        have h0 : p.natDegree = 0 := by
          rcases eq_or_ne p 0 with rfl | h
          · simp
          · rw [Polynomial.degree_eq_natDegree h] at hd
            simpa using hd
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        simp
      · rcases eq_or_ne p.divX 0 with he | he
        · simp [he]
        · have hp : p ≠ 0 := fun hb => he (by simp [hb])
          rw [Polynomial.degree_eq_natDegree hp] at hd
          rw [Polynomial.degree_eq_natDegree he,Polynomial.natDegree_divX_eq_natDegree_tsub_one]
          norm_cast at hd ⊢
          omega
    have he := congrArg (Polynomial.eval η) (Polynomial.X_mul_divX_add p)
    rw [coefficients,evalCoeffs,ih _ hd',add_comm]
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using he

theorem symbolic_compare {d : ℕ} (p : ℝ[X]) (hd : p.degree < d) :
    let result := compareCoeffs (coefficients d p)
    result.2 ≤ 2*d ∧ ∀ᶠ η in PositiveLimit, HasSign result.1 (p.eval η) := by
  exact ⟨by simpa using compareCoeffs_cost (coefficients d p),
    by simpa only [← coefficients_sound p hd] using compareCoeffs_sound (coefficients d p)⟩

end DCH.Perturb
