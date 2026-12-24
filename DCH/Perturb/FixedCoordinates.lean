module

public import DCH.Perturb.FixedForm
import Mathlib.Tactic

/-! The six coefficient slots can occur inside any larger set of auxiliary parameters. Horner evaluation is polynomial in all those inputs. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

def Axis : ℕ → Type
  | 0 => Empty
  | n+1 => Unit ⊕ Axis n

def single (x : ℝ) (_ : Unit) := x

def coordinates : (n : ℕ) → Vector n → Axis n → ℝ
  | 0 => fun _ i => Empty.elim i
  | n+1 => both single (coordinates n)

theorem coefficients_compile (n : ℕ) : Compiles (small n) (coordinates n) := by
  induction n with
  | zero =>
    intro V p
    let f : V ⊕ Axis 0 → V := Sum.elim id Empty.elim
    refine ⟨[MvPolynomial.rename f p],fun v => Eventually.of_forall fun x => ?_⟩
    have eval := test_one v (MvPolynomial.rename f p)
    have e : v ∘ f=Sum.elim v (coordinates 0 x) := by
      funext i
      rcases i with i|i
      · rfl
      · exact Empty.elim i
    rw [MvPolynomial.eval_rename,e] at eval
    exact eval
  | succ n ih => exact epsilon.pair ih

theorem polynomial_weight {α X V : Type} {a : X → α → ℝ} {f : (V → ℝ) → X → ℝ}
    (h : Form a f) {n : ℕ} {w : X → Vector n} (u : Follows a (coordinates n) w) :
    Form a (fun v x => horner (w x) (f v x)) := by
  induction n with
  | zero => exact Form.scalar 0
  | succ n ih =>
    have first : Follows a single (fun x => (w x).1) :=
      u.trans (left (a:=single) (b:=coordinates n))
    have tail : Follows a (coordinates n) (fun x => (w x).2) :=
      u.trans (right (a:=single) (b:=coordinates n))
    exact (first.load ()).add (h.mul (ih tail))

end DCH.Perturb.Fixed
