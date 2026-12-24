module

public import DCH.Perturb.FixedUnivariate
public import DCH.Perturb.Machine.CompiledSign
import Mathlib.Tactic

/-! Turn a fixed comparison tape into one finite instruction table. Operand registers survive the comparison and the routine never allocates. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

open PointerMachine Sparse Sparse.Physical Sparse.Physical.ScalarBank
variable {N F : ℕ}

abbrev Scalar (N : ℕ) := MvPolynomial (Fin N) ℝ

theorem formula (p : Scalar N) :
    ∃e : PointerMachine.Expr (Fin N),∀v,e.eval v=MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨.const x,fun _ => by simp [PointerMachine.Expr.eval]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨.binary .add a b,fun _ => by simp [PointerMachine.Expr.eval,Arithmetic.eval,ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    exact ⟨.binary .mul a (.var i),fun _ => by simp [PointerMachine.Expr.eval,Arithmetic.eval,ha]⟩

def program (xs : Tape (Fin N)) : Table xs.length N :=
  ⟨fun i => .const (i.val : ℝ),fun i => (formula (xs.get i)).choose⟩

theorem shifted (v : Fin N → ℝ) (xs : Tape (Fin N)) (x : ℝ) (k : ℕ) :
    (polynomial ((List.finRange xs.length).map
      (fun i => (k+i.val,MvPolynomial.eval v (xs.get i))))).eval x =
      x^k*evalCoeffs (xs.map (MvPolynomial.eval v)) x := by
  induction xs generalizing k with
  | nil => simp [polynomial,evalCoeffs]
  | cons p xs ih =>
    rw [show List.finRange (p::xs).length = (0 : Fin (xs.length+1)) :: (List.finRange xs.length).map Fin.succ from List.finRange_succ, List.map_cons,List.map_map]
    simp only [Function.comp_def,Fin.val_zero,add_zero,Fin.val_succ,List.get_cons_zero,
      polynomial,Polynomial.eval_add,Polynomial.eval_monomial,List.map_cons,evalCoeffs]
    have eq :
        (fun i : Fin xs.length => (k+i.val.succ,MvPolynomial.eval v ((p::xs).get i.succ))) =
        (fun i : Fin xs.length => (k+1+i.val,MvPolynomial.eval v (xs.get i))) := by
      funext i
      exact Prod.ext (by dsimp;omega) rfl
    rw [eq,ih,pow_succ]
    ring

theorem singleton_sign {o u : Ordering} {z : ℝ} (a : HasSign o z) (b : HasSign u z) : o=u := by
  cases o <;> cases u <;> simp only [HasSign] at a b <;> first | rfl | exfalso; linarith

theorem run (xs : Tape (Fin N)) (v : Fin N → ℝ)
    (s : Store (registers xs.length N (program xs).cap) F) (load : Typed v s) :
    ∃t,((program xs).routine F).Runs s t (program xs).clock s.size ∧ t.heap=s.heap ∧ Typed v t ∧
      t.reg (slot N (program xs).cap (tmp xs.length 1))=.scalar (encode (test v xs)) := by
  obtain ⟨t,o,execution,heap,stored,answer,sound⟩ :=
    (program xs).compare v Fin.val (fun _ => rfl) s load
  have coeff (i : Fin xs.length) :
      ((program xs).coeff i).eval v=MvPolynomial.eval v (xs.get i) :=
    (formula _).choose_spec v
  simp only [coeff] at sound
  obtain ⟨x,h₁,h₂⟩ := (sound.and (compareCoeffs_sound (xs.map (MvPolynomial.eval v)))).exists
  have eq := shifted v xs x 0
  simp only [zero_add,pow_zero,one_mul] at eq
  rw [eq] at h₁
  rw [singleton_sign h₁ h₂] at answer
  exact ⟨t,execution,heap,stored,answer⟩

end DCH.Perturb.Fixed
