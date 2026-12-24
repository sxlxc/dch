module

public import DCH.Perturb.Predicate
import Mathlib.Tactic

/-! Historical interval-tree keys retain the two input records defining
their crossing. A midpoint separator retains two such keys. Comparing a
query with either form uses bounded-depth expressions even after its
defining lines have left the current envelope. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.HistoricalKey
open Filter Polynomial Sparse
open scoped Polynomial Topology

structure Edge where
  left : Point
  right : Point
  increasing : left.1 < right.1

def Edge.form (e : Edge) : Expr :=
  ((.ordinate e.right : Expr).sub (.ordinate e.left)).mul (.scalar (e.right.1-e.left.1)⁻¹)

def Edge.value (e : Edge) (tag : Point → ℕ) (η : ℝ) :=
  edgeSlope (lift (serialError tag) η e.left) (lift (serialError tag) η e.right)

theorem Edge.form_value (e : Edge) (tag : Point → ℕ) (η : ℝ) : e.form.number tag η = e.value tag η := by
  simp [form,value,Expr.number,Expr.poly,Expr.sub,serialHeight_eval,lift,edgeSlope,div_eq_mul_inv,sub_eq_add_neg]

def cut (a b : Edge) : Expr := (a.form.add b.form).mul (.scalar (1/2))
def compareCut (q : Expr) (a b : Edge) := q.sub (cut a b)

theorem cut_value (a b : Edge) (tag : Point → ℕ) (η : ℝ) :
    (cut a b).number tag η = (a.value tag η + b.value tag η)/2 := by
  rw [←a.form_value,←b.form_value]
  simp [cut,Expr.number,Expr.poly,div_eq_mul_inv]

/-- The query can be a supplied real coordinate or another stored key.
The cost bound depends on expression depth alone. -/
theorem compare_cut (q : Expr) (depth : q.depth ≤ 3) (a b : Edge) (tag : Point → ℕ) :
    let run := (compareCut q a b).compare (fun p => serialExponent 3 (tag p))
    run.time ≤ Expr.signBudget 7 ∧
    ∀ᶠ η in PositiveLimit, HasSign run.ret (q.number tag η - (a.value tag η+b.value tag η)/2) := by
  have bound : (compareCut q a b).depth ≤ 7 := by
    simp [compareCut,cut,Edge.form,Expr.sub,Expr.depth]; omega
  refine ⟨Expr.compare_cost_of_depth _ bound tag,?_⟩
  filter_upwards [((compareCut q a b).compare_spec tag).2] with η he
  change HasSign _ ((compareCut q a b).number tag η) at he
  simpa only [compareCut,Expr.number_sub,cut_value] using he

private theorem exponent_gt (n : ℕ) : 2 < serialExponent 3 n := by
  have h : 0 < 3^n := by positivity
  unfold serialExponent; omega

private theorem exponent_eq {i j : ℕ} (eq : serialExponent 3 i = serialExponent 3 j) : i = j := by
  unfold serialExponent at eq
  exact (Nat.pow_right_injective (by decide : 2 ≤ 3)) (by change 3^i = 3^j; omega)

theorem serial_coeff {S : Set Point} {tag : Point → ℕ} (ht : S.InjOn tag)
    {p q : Point} (hp : p ∈ S) (hq : q ∈ S) :
    (serialHeight 3 tag p).coeff (serialExponent 3 (tag q)) = if p = q then 1 else 0 := by
  classical
  have pos := exponent_gt (tag q)
  have nz : serialExponent 3 (tag q) ≠ 0 := by omega
  have nt : serialExponent 3 (tag q) ≠ 2 := by omega
  have same : serialExponent 3 (tag q) = serialExponent 3 (tag p) ↔ p = q :=
    ⟨fun e => (ht hq hp (exponent_eq e)).symm,fun e => by rw [e]⟩
  simp only [serialHeight,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,nz,nt,same,ite_false,mul_zero,zero_add]

theorem Edge.form_coeff {S : Set Point} {tag : Point → ℕ} (ht : S.InjOn tag) (e : Edge)
    (hl : e.left ∈ S) (hr : e.right ∈ S) {z : Point} (hz : z ∈ S) :
    (e.form.poly tag).coeff (serialExponent 3 (tag z)) =
      ((if e.right = z then 1 else 0) - (if e.left = z then 1 else 0)) / (e.right.1-e.left.1) := by
  classical
  simp [form,Expr.sub,Expr.poly,serial_coeff ht hr hz,serial_coeff ht hl hz,div_eq_mul_inv,sub_eq_add_neg]

/-- Equal crossing polynomials identify the same ordered pair of input
records. At either endpoint its unique height coefficient has a definite
sign, so the left endpoint is recovered even when the pairs overlap. -/
theorem Edge.form_injective {S : Set Point} {tag : Point → ℕ} (ht : S.InjOn tag) {a b : Edge}
    (al : a.left ∈ S) (ar : a.right ∈ S) (bl : b.left ∈ S) (br : b.right ∈ S)
    (same : a.form.poly tag = b.form.poly tag) : a = b := by
  have coeff (z : Point) (hz : z ∈ S) := congrArg (fun p : ℝ[X] => p.coeff (serialExponent 3 (tag z))) same
  have left := coeff a.left al
  have right := coeff a.right ar
  have ane : a.right ≠ a.left := fun h => a.increasing.ne (congrArg Prod.fst h.symm)
  have pos : 0 < b.right.1-b.left.1 := sub_pos.mpr b.increasing
  have pos' : 0 < a.right.1-a.left.1 := sub_pos.mpr a.increasing
  simp only [a.form_coeff ht al ar al,b.form_coeff ht bl br al,ite_true,ite_eq_right ane,zero_sub] at left
  simp only [a.form_coeff ht al ar ar,b.form_coeff ht bl br ar,ite_true,ite_eq_right ane.symm,sub_zero] at right
  have l : b.left = a.left := by
    by_contra h
    rw [ite_eq_right h,sub_zero] at left
    have neg : (-1:ℝ)/(a.right.1-a.left.1) < 0 := div_neg_of_neg_of_pos (by norm_num) pos'
    rw [left] at neg
    exact neg.not_ge (div_nonneg (by split <;> norm_num) pos.le)
  have r : b.right = a.right := by
    by_contra h
    rw [ite_eq_right h,zero_sub] at right
    have positive : 0 < (1:ℝ)/(a.right.1-a.left.1) := one_div_pos.mpr pos'
    rw [right] at positive
    exact positive.not_ge (div_nonpos_of_nonpos_of_nonneg (by split <;> norm_num) pos.le)
  cases a; cases b; congr 1 <;> first | exact l.symm | exact r.symm

/-- One positive specialization distinguishes all finite keys retained in
a finite execution prefix. The live set need not contain either endpoint. -/
theorem eventually_distinct (history : Finset Edge) {S : Set Point} {tag : Point → ℕ}
    (ht : S.InjOn tag) (records : ∀ e ∈ history, e.left ∈ S ∧ e.right ∈ S) :
    ∀ᶠ η in PositiveLimit, Set.InjOn (fun e : Edge => e.value tag η) (↑history : Set Edge) := by
  classical
  have allKeys : ∀ᶠ η in PositiveLimit, ∀ a ∈ history, ∀ b ∈ history,
      a ≠ b → a.value tag η ≠ b.value tag η := by
    refine (eventually_all_finset _).mpr fun a ha => (eventually_all_finset _).mpr fun b hb => ?_
    by_cases eq : a = b
    · exact Filter.Eventually.of_forall (fun _ h => (h eq).elim)
    have neq : a.form.poly tag - b.form.poly tag ≠ 0 :=
      sub_ne_zero.mpr fun same => eq (Edge.form_injective ht (records a ha).1 (records a ha).2
        (records b hb).1 (records b hb).2 same)
    have near : PositiveLimit ≤ (cofinite : Filter ℝ) :=
      (nhdsWithin_mono 0 (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)).trans (nhdsNE_le_cofinite _)
    filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite neq).filter_mono near] with η hn _
    exact sub_ne_zero.mp (by simpa only [Polynomial.eval_sub,←a.form_value,←b.form_value,Expr.number] using hn)
  filter_upwards [allKeys] with η ok a ha b hb eq
  by_contra ne
  exact ok a ha b hb ne eq

end DCH.Perturb.HistoricalKey
