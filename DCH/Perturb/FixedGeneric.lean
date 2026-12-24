module

public import DCH.Perturb.FixedSupport
import Mathlib.Tactic

/-! Specialize one coefficient at a time. Every nonzero incidence survives at sufficiently small positive parameters, with no evolving ranks or stored exponent counter. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

variable {P : MvPolynomial Point ℝ} {D : Finset Point}

theorem nonzero_near {A : ℝ[X]} {x : ℝ} (h : A.eval x≠0) :
    ∀ᶠ t in PositiveLimit,A.eval t≠0 := by
  have hf : PositiveLimit ≤ (cofinite : Filter ℝ) :=
    (nhdsWithin_mono 0 (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)).trans
      (nhdsNE_le_cofinite _)
  exact (Polynomial.eventually_eval_ne_zero_cofinite (show A≠0 by rintro rfl;exact h (by simp))).filter_mono hf

theorem affine {f g : Point → ℝ} {x : ℝ}
    (h : MvPolynomial.eval (fun p => f p+g p*x) P≠0) :
    ∀ᶠ t in PositiveLimit,MvPolynomial.eval (fun p => f p+g p*t) P≠0 := by
  let v (p : Point) := Polynomial.C (f p)+Polynomial.C (g p)*Polynomial.X
  let A := MvPolynomial.eval₂Hom Polynomial.C v P
  have spec (t : ℝ) : A.eval t=MvPolynomial.eval (fun p => f p+g p*t) P := by
    rw [show A=MvPolynomial.eval₂Hom Polynomial.C v P from rfl,eval_assignment]
    simp [v]
  simpa only [spec] using nonzero_near (A:=A) (x:=x) (by rw [spec];exact h)

theorem generic {n : ℕ} (f g : Point → ℝ)
    (h : ∃w : Vector n,MvPolynomial.eval (fun p => f p+g p*horner w p.1) P≠0) :
    ∀ᶠ w in small n,MvPolynomial.eval (fun p => f p+g p*horner w p.1) P≠0 := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨⟨⟩,hw⟩ := h
    exact eventually_pure.mpr hw
  | succ n ih =>
    obtain ⟨⟨a,w⟩,hw⟩ := h
    let b (p : Point) := f p+g p*p.1*horner w p.1
    have h₀ : MvPolynomial.eval (fun p => b p+g p*a) P≠0 := by
      convert hw using 3
      funext p
      rw [horner]
      unfold b
      ring
    change ∀ᶠ t in PositiveLimit,∀ᶠ u in small n,
      MvPolynomial.eval (fun p => f p+g p*horner (n:=n+1) (t,u) p.1) P≠0
    filter_upwards [affine h₀] with t ht
    have h₁ : MvPolynomial.eval (fun p => (f p+g p*t)+g p*p.1*horner w p.1) P≠0 := by
      simpa only [b,add_right_comm (f _) (g _*_ * _) (g _*t)] using ht
    filter_upwards [ih (fun p => f p+g p*t) (fun p => g p*p.1) ⟨w,h₁⟩] with u hu
    simpa only [horner,mul_add,← mul_assoc,← add_assoc] using hu

def move (w : Weights) (η : ℝ) := lift (fun p t => t*weight w p) η

theorem avoids (hx : Set.InjOn Prod.fst (↑D : Set Point)) :
    ∀ᶠ w in small 6,∀ᶠ η in PositiveLimit,GeneralPosition (D.image (move w η)) := by
  have start : ∀ᶠ w in small 6,∀P∈conditions D,
      MvPolynomial.eval (fun p => p.2+p.1^2+weight w p) P≠0 := by
    apply (eventually_all_finset _).mpr
    intro P hp
    let f (p : Point) := p.2+p.1^2
    simpa only [one_mul,weight] using generic (P:=P) (n:=6) f (fun _ => 1)
      (by simpa only [one_mul,weight] using weight_witness hp hx f)
  filter_upwards [start] with w hw
  have good : ∀ᶠ η in PositiveLimit,∀P∈conditions D,
      MvPolynomial.eval (fun p => (move w η p).2) P≠0 := by
    apply (eventually_all_finset _).mpr
    intro P hp
    let A := MvPolynomial.eval₂Hom Polynomial.C (cubic (weight w)) P
    have one : A.eval 1 ≠ 0 := by
      unfold A
      rw [eval_assignment]
      simpa [cubic] using hw P hp
    simpa only [A,eval_assignment,eval_cubic,move] using nonzero_near one
  filter_upwards [good] with η h
  exact position_of_conditions D hx _ h

end DCH.Perturb.Fixed
