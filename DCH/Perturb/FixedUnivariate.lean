module

public import DCH.Perturb.FixedTape
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Eliminate a positive infinitesimal using the first nonzero coefficient. Reversing the polynomial gives the corresponding test at positive infinity, including the zero polynomial. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

open MvPolynomial
variable {V : Type}

abbrev Uni (V : Type) := Polynomial (MvPolynomial V ℝ)

def descend : ℕ → Uni V → Tape V
  | 0, _ => []
  | n+1, p => p.coeff 0 :: descend n p.divX

theorem descend_eval (n : ℕ) (p : Uni V) (v : V → ℝ) :
    (descend n p).map (eval v)=coefficients n (p.map (eval v)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have d : p.divX.map (eval v)=(p.map (eval v)).divX := by
      ext
      rw [Polynomial.coeff_map,Polynomial.coeff_divX,Polynomial.coeff_divX,Polynomial.coeff_map]
    rw [descend,List.map_cons,ih,d,coefficients,Polynomial.coeff_map]

def signTape (p : Uni V) := descend (p.natDegree+1) p

theorem signTape_sound (p : Uni V) (v : V → ℝ) :
    ∀ᶠ x in PositiveLimit,HasSign (test v (signTape p)) (p.eval₂ (eval v) x) := by
  let q := p.map (eval v)
  have deg : q.degree < (↑(p.natDegree+1) : WithBot ℕ) :=
    Polynomial.degree_map_le.trans_lt (Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
  simpa only [test,signTape,descend_eval,q,Polynomial.eval_map] using (symbolic_compare q deg).2

theorem atInfinity (p : Uni V) (v : V → ℝ) :
    ∀ᶠ x in (atTop : Filter ℝ),HasSign (test v (signTape p.reverse)) (p.eval₂ (eval v) x) := by
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually (signTape_sound p.reverse v),
    eventually_gt_atTop (0:ℝ)] with x sign pos
  let _ := invertibleOfNonzero pos.ne'
  have eq := Polynomial.eval₂_reverse_mul_pow (eval v) x p
  rw [invOf_eq_inv] at eq
  rw [←eq]
  have positive := pow_pos pos p.natDegree
  generalize test v (signTape p.reverse)=o at sign ⊢
  cases o <;> simp only [HasSign] at sign ⊢
  · exact mul_neg_of_neg_of_pos sign positive
  · rw [sign,zero_mul]
  · exact mul_pos sign positive

def extract (p : MvPolynomial (V ⊕ Unit) ℝ) : Uni V :=
  optionEquivLeft ℝ V (rename (Sum.elim some fun _ => none) p)

theorem evaluate (p : MvPolynomial (V ⊕ Unit) ℝ) (v : V → ℝ) (x : ℝ) :
    (extract p).eval₂ (eval v) x=eval (Sum.elim v (fun _ => x)) p := by
  rw [extract,Polynomial.eval₂_eq_eval_map,←optionEquivLeft_elim_eval,eval_rename]
  have e : (fun i => Option.elim i x v) ∘ Sum.elim some (fun _ : Unit => none) =
      Sum.elim v (fun _ => x) := by
    funext i
    cases i <;> rfl
  rw [e]

theorem epsilon : Compiles PositiveLimit (fun x (_ : Unit) => x) := by
  intro V p
  exact ⟨signTape (extract p),fun v => by simpa only [evaluate] using signTape_sound (extract p) v⟩

theorem infinity : Compiles (atTop : Filter ℝ) (fun x (_ : Unit) => x) := by
  intro V p
  exact ⟨signTape (extract p).reverse,fun v => by simpa only [evaluate] using atInfinity (extract p) v⟩

end DCH.Perturb.Fixed
