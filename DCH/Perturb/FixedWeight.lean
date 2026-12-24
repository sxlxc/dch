module

public import DCH.Perturb.Incidence
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic

/-! A polynomial of degree at most five can prescribe the weights at the six columns used by any one incidence predicate. The six coefficients will be external infinitesimals shared by every record. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

def Vector : ℕ → Type
  | 0 => Unit
  | n+1 => ℝ × Vector n

def small : (n : ℕ) → Filter (Vector n)
  | 0 => pure ()
  | n+1 => PositiveLimit.curry (small n)

scoped instance curry_neBot {α β : Type} {l : Filter α} {m : Filter β}
    [l.NeBot] [m.NeBot] : (l.curry m).NeBot := by
  constructor
  intro eq
  have e : ∀ᶠ _ in l.curry m,False := by rw [eq];simp
  obtain ⟨_,h⟩ := (eventually_curry_iff.mp e).exists
  exact h.exists.choose_spec

instance small_neBot (n : ℕ) : NeBot (small n) := by
  induction n with
  | zero => exact inferInstanceAs (NeBot (pure ()))
  | succ n ih =>
    change NeBot (PositiveLimit.curry (small n))
    infer_instance

def horner : {n : ℕ} → Vector n → ℝ → ℝ
  | 0,_,_ => 0
  | n+1,(a,v),x => a+x*horner (n:=n) v x

def pack : (n : ℕ) → (ℕ → ℝ) → Vector n
  | 0,_ => ()
  | n+1,f => (f 0,pack n (fun i => f (i+1)))

theorem expand (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    horner (pack n f) x=∑i∈Finset.range n,f i*x^i := by
  induction n generalizing f with
  | zero => simp [horner]
  | succ n ih =>
    rw [pack,horner,ih,Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

abbrev Weights := Vector 6

def weight (w : Weights) (p : Point) : ℝ := horner (n:=6) w p.1

theorem interpolate {T : Finset Point} (hx : Set.InjOn Prod.fst (↑T : Set Point))
    (size : T.card≤6) (f : Point → ℝ) :
    ∃w : Weights,∀p∈T,weight w p=f p := by
  let A := Lagrange.interpolate T Prod.fst f
  have deg : A.degree < (↑6 : WithBot ℕ) :=
    (Lagrange.degree_interpolate_lt f hx).trans_le (WithBot.coe_le_coe.mpr size)
  have bound : A.natDegree<6 := by
    by_cases h : A=0
    · simp [h]
    rw [Polynomial.degree_eq_natDegree h] at deg
    exact WithBot.coe_lt_coe.mp deg
  refine ⟨pack 6 A.coeff,fun p m => ?_⟩
  rw [weight,expand,←Polynomial.eval_eq_sum_range' bound]
  exact Lagrange.eval_interpolate_at_node f hx m

end DCH.Perturb.Fixed
