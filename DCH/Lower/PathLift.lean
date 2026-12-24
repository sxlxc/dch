module

public import DCH.Lower.Variety

/-! Quadratic equations for a single arithmetic instruction or test.
Two witnesses per charged vertex handle the strict sign tests.
A square root needs its nonnegative branch. -/

@[expose] public section

noncomputable section

namespace DCH.AlgebraicTree

open MvPolynomial

def Operand.poly {ι σ : Type} (v : ι → σ) : Operand ι → MvPolynomial σ ℝ
  | .reg i => X (v i)
  | .const c => C c

theorem Operand.eval_poly {ι σ : Type} (v : ι → σ) (x : σ → ℝ) (a : Operand ι) :
    MvPolynomial.eval x (a.poly v) = a.read (x ∘ v) := by
  cases a <;> simp [Operand.poly,Operand.read]

theorem Operand.poly_degree {ι σ : Type} (v : ι → σ) (a : Operand ι) :
    (a.poly v).totalDegree ≤ 1 := by cases a <;> simp [poly]

/-- Two additional real coordinates per instruction suffice for pure equations.
For division the second records a reciprocal; for a square root it witnesses
the nonnegative sign of the computed root. -/
def Instruction.graphEquations {ι σ : Type} (v : ι → σ) (out aux : σ) :
    Instruction ι → List (MvPolynomial σ ℝ)
  | .binary .add a j => [X out - (a.poly v + X (v j))]
  | .binary .sub a j => [X out - (a.poly v - X (v j))]
  | .binary .mul a j => [X out - a.poly v * X (v j)]
  | .binary .div a j => [X (v j) * X out - a.poly v, X (v j)*X aux - 1]
  | .sqrt j => [X out^2 - X (v j), X aux^2 - X out]

theorem Instruction.graph_degree {ι σ : Type} (v : ι → σ) (r a : σ) (op : Instruction ι) :
    ∀ p ∈ op.graphEquations v r a, p.totalDegree ≤ 2 := by
  have add (p q : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
      (p+q).totalDegree ≤ 2 := (totalDegree_add p q).trans (max_le hp hq)
  have sub (p q : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
      (p-q).totalDegree ≤ 2 := (totalDegree_sub p q).trans (max_le hp hq)
  have mul (p q : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
      (p*q).totalDegree ≤ 2 := (totalDegree_mul p q).trans (add_le_add hp hq)
  have hx (s : σ) : (X s : MvPolynomial σ ℝ).totalDegree ≤ 1 := by simp
  cases op with
  | binary b w i =>
    have hw := w.poly_degree v
    have hw₂ := hw.trans (by decide : 1 ≤ 2)
    have hx₂ (s : σ) := (hx s).trans (by decide : 1 ≤ 2)
    cases b <;> simp [graphEquations]
    · exact sub _ _ (hx₂ _) (add _ _ hw₂ (hx₂ _))
    · exact sub _ _ (hx₂ _) (sub _ _ hw₂ (hx₂ _))
    · exact sub _ _ (hx₂ _) (mul _ _ hw (hx _))
    · exact ⟨sub _ _ (mul _ _ (hx _) (hx _)) hw₂, sub _ _ (mul _ _ (hx _) (hx _)) (by simp)⟩
  | sqrt i =>
    simp [graphEquations]
    constructor <;> apply sub <;> simp

/-- Numerical meaning of the lifted instruction. The arbitrary values assigned
to the extra witness of a +, −, × instruction carry no information. -/
theorem Instruction.graph_eval {ι σ : Type} (v : ι → σ) (out aux : σ) (z : σ → ℝ)
    (op : Instruction ι) :
    (∀ p ∈ op.graphEquations v out aux, MvPolynomial.eval z p = 0) ↔
    (op.eval (z ∘ v) = some (z out) ∧
      match op with
      | .binary .div _ j => z (v j) * z aux = 1
      | .sqrt _ => z aux^2 = z out
      | _ => True) := by
  cases op with
  | binary b a j =>
    cases b <;> simp [graphEquations,Instruction.eval,Operand.eval_poly,sub_eq_zero]
    · exact eq_comm
    · exact eq_comm
    · exact eq_comm
    · by_cases h : z (v j) = 0
      · simp [h]
      · simp [h,div_eq_iff h,mul_comm]
        tauto
  | sqrt j =>
    simp [graphEquations,Instruction.eval,sub_eq_zero]
    intro ha
    constructor
    · intro he
      have hpos : 0 ≤ z (v j) := he ▸ sq_nonneg _
      have ho : 0 ≤ z out := ha ▸ sq_nonneg _
      exact ⟨hpos, he ▸ Real.sqrt_sq ho⟩
    · rintro ⟨hp,he⟩
      exact he ▸ Real.sq_sqrt hp

/-- A fixed canonical witness that realizes every defined instruction. -/
def Instruction.auxValue {ι : Type} (x : ι → ℝ) (r : ℝ) : Instruction ι → ℝ
  | .binary .div _ j => (x j)⁻¹
  | .sqrt _ => Real.sqrt r
  | _ => 0

theorem Instruction.graph_complete {ι σ : Type} (v : ι → σ) (out aux : σ) (z : σ → ℝ)
    (op : Instruction ι) (he : op.eval (z ∘ v) = some (z out))
    (hw : z aux = op.auxValue (z ∘ v) (z out)) :
    ∀ p ∈ op.graphEquations v out aux, MvPolynomial.eval z p = 0 := by
  apply (op.graph_eval _ _ _ _).2
  refine ⟨he,?_⟩
  cases op with
  | binary b a j =>
    cases b <;> simp_all [Instruction.auxValue, Instruction.eval]
  | sqrt j =>
    have h : 0 ≤ z out := by
      simp [Instruction.eval] at he
      exact he.2 ▸ Real.sqrt_nonneg _
    simpa [auxValue, hw] using Real.sq_sqrt h

/-- A sign test after fixing its exit bit. The cases express equality,
disequality, weak positivity, and strict positivity in a chosen sign. -/
inductive SignConstraint where
  | zero | nonzero | pos | nonneg | neg | nonpos

def Test.constraint : Test → Bool → SignConstraint
  | .positive, true => .pos
  | .positive, false => .nonpos
  | .nonnegative, true => .nonneg
  | .nonnegative, false => .neg
  | .zero, true => .zero
  | .zero, false => .nonzero

def SignConstraint.holds : SignConstraint → ℝ → Prop
  | .zero, x => x = 0
  | .nonzero, x => x ≠ 0
  | .pos, x => 0 < x
  | .nonneg, x => 0 ≤ x
  | .neg, x => x < 0
  | .nonpos, x => x ≤ 0

theorem Test.constraint_iff (test : Test) (b : Bool) (x : ℝ) :
    (test.constraint b).holds x ↔ test.eval x = b := by
  cases test <;> cases b <;> simp [constraint,SignConstraint.holds,Test.eval]

def SignConstraint.equations {σ : Type} (v r a : σ) :
    SignConstraint → List (MvPolynomial σ ℝ)
  | .zero => [X v]
  | .nonzero => [X v*X r - 1]
  | .pos => [X v - X r^2, X r*X a - 1]
  | .nonneg => [X v - X r^2]
  | .neg => [X v + X r^2, X r*X a - 1]
  | .nonpos => [X v + X r^2]

theorem SignConstraint.degree {σ : Type} (v r a : σ) (s : SignConstraint) :
    ∀ p ∈ s.equations v r a, p.totalDegree ≤ 2 := by
  have hmul (i j : σ) : (X i * X j : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    exact (totalDegree_mul _ _).trans (by simp)
  have hone (i j : σ) : (X i * X j - 1 : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    exact (totalDegree_sub _ _).trans (max_le (hmul _ _) (by simp))
  have hsub : (X v - X r ^ 2 : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    exact (totalDegree_sub _ _).trans (by simp)
  have hadd : (X v + X r ^ 2 : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
    exact (totalDegree_add _ _).trans (by simp)
  cases s <;> simp [equations, hsub, hadd, hone]

theorem SignConstraint.sound {σ : Type} (s : SignConstraint) (z : σ → ℝ) (v r a : σ)
    (hz : ∀ p ∈ s.equations v r a, MvPolynomial.eval z p = 0) : s.holds (z v) := by
  cases s <;> simp [equations,holds,sub_eq_zero] at hz ⊢
  · exact hz
  · intro h; simp [h] at hz
  · nlinarith [sq_pos_of_ne_zero (show z r ≠ 0 by intro h; simp [h] at hz),hz.1]
  · linarith [sq_nonneg (z r)]
  · nlinarith [sq_pos_of_ne_zero (show z r ≠ 0 by intro h; simp [h] at hz),hz.1]
  · linarith [sq_nonneg (z r)]

def SignConstraint.witness : SignConstraint → ℝ → ℝ × ℝ
  | .zero, _ => (0,0)
  | .nonzero, x => (x⁻¹,0)
  | .pos, x => (Real.sqrt x,(Real.sqrt x)⁻¹)
  | .nonneg, x => (Real.sqrt x,0)
  | .neg, x => (Real.sqrt (-x),(Real.sqrt (-x))⁻¹)
  | .nonpos, x => (Real.sqrt (-x),0)

theorem SignConstraint.complete {σ : Type} (s : SignConstraint) (z : σ → ℝ) (v r a : σ)
    (hv : s.holds (z v)) (hr : z r = (s.witness (z v)).1) (ha : z a = (s.witness (z v)).2) :
    ∀ p ∈ s.equations v r a, MvPolynomial.eval z p = 0 := by
  cases s <;> simp [holds,witness,equations,sub_eq_zero] at hv hr ha ⊢
  · exact hv
  · simp [hr,hv]
  · simp [hr,ha,Real.sq_sqrt hv.le,(Real.sqrt_pos.mpr hv).ne']
  · simp [hr,Real.sq_sqrt hv]
  · have hn := neg_pos.mpr hv
    simp [hr,ha,Real.sq_sqrt hn.le,(Real.sqrt_pos.mpr hn).ne']
  · simp [hr,Real.sq_sqrt (neg_nonneg.mpr hv)]

end DCH.AlgebraicTree
