module

public import DCH.Perturb.Sparse
import Mathlib.Tactic

/-! A sparse arithmetic evaluator for fixed geometric predicates. Exponents
are manipulated by addition, equality and order only. Each expression leaf
carries a scalar or the three terms read from one lifted input record. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse
open Polynomial Cslib.Algorithms.Lean
open scoped Polynomial

def Times (a b : Term) : Term := (a.1+b.1,a.2*b.2)

def timesRow (a : Term) : List Term → TimeM ℕ (List Term)
  | [] => ⟨[],1⟩
  | t :: tail => do
    let row ← timesRow a tail
    TimeM.tick 4
    return Times a t :: row

theorem timesRow_spec (a : Term) (L : List Term) :
    polynomial (timesRow a L).ret = monomial a.1 a.2 * polynomial L ∧
    (timesRow a L).ret.length = L.length ∧ (timesRow a L).time = 4*L.length+1 := by
  induction L with
  | nil => simp [timesRow,polynomial]
  | cons t tail ih => simp [timesRow,polynomial,Times,mul_add,monomial_mul_monomial,ih]

/-- A linked-list append, charged for each cell of the left list. -/
def append (l r : List Term) : TimeM ℕ (List Term) := ⟨l++r,l.length+1⟩

theorem polynomial_append (a b : List Term) :
    polynomial (a++b) = polynomial a+polynomial b := by
  induction a with
  | nil => simp [polynomial]
  | cons a l ih => simp [polynomial,ih,add_assoc]

def timesList (r : List Term) : List Term → TimeM ℕ (List Term)
  | [] => ⟨[],1⟩
  | a :: tail => do
    let row ← timesRow a r
    let more ← timesList r tail
    append row more

theorem timesList_spec (l r : List Term) :
    polynomial (timesList r l).ret = polynomial l * polynomial r ∧
    (timesList r l).ret.length = l.length*r.length ∧
    (timesList r l).time = (5*r.length+2)*l.length+1 := by
  induction l with
  | nil => simp [timesList,polynomial]
  | cons a tail ih =>
    obtain ⟨val,len,cost⟩ := timesRow_spec a r
    simp [timesList,append,polynomial,polynomial_append,val,len,cost,ih,add_mul,Nat.mul_add]
    omega

inductive Expr
  | scalar (x : ℝ)
  | ordinate (p : Point)
  | add (left right : Expr)
  | mul (left right : Expr)

namespace Expr

def sub (a b : Expr) := add a (mul (.scalar (-1)) b)

def terms : Expr → ℕ
  | .scalar _ => 1
  | .ordinate _ => 3
  | .add l r => l.terms + r.terms
  | .mul l r => l.terms * r.terms

/-- Counts arithmetic, comparisons and linear list construction. -/
def work : Expr → ℕ
  | .scalar _ => 1
  | .ordinate _ => 4
  | .add l r => l.work+r.work+(l.terms+1)
  | .mul l r => l.work+r.work+((5*r.terms+2)*l.terms+1)

def poly (tag : Point → ℕ) : Expr → ℝ[X]
  | .scalar x => C x
  | .ordinate p => serialHeight 3 tag p
  | .add l r => l.poly tag + r.poly tag
  | .mul l r => l.poly tag * r.poly tag

/-- Read a stored exponent. Its scalar value was assigned at insertion. -/
def expand (e : Point → ℕ) : Expr → TimeM ℕ (List Term)
  | .scalar x => ⟨[(0,x)],1⟩
  | .ordinate p => ⟨[(0,p.2),(2,p.1*p.1),(e p,1)],4⟩
  | .add l r => do
    let a ← l.expand e
    let b ← r.expand e
    append a b
  | .mul l r => do
    let a ← l.expand e
    let b ← r.expand e
    timesList b a

theorem expand_spec (E : Expr) (tag : Point → ℕ) :
    let result := E.expand (fun p => serialExponent 3 (tag p))
    polynomial result.ret = E.poly tag ∧ result.ret.length = E.terms ∧ result.time = E.work := by
  induction E with
  | scalar x => simp [expand,poly,terms,work,polynomial]
  | ordinate p =>
    simp [expand,poly,terms,work,polynomial,serialHeight,← C_mul_X_pow_eq_monomial,← pow_two,add_assoc]
  | add l r il ir =>
    simp [expand,append,poly,terms,work,polynomial_append,il,ir,Nat.add_assoc]
  | mul l r il ir =>
    obtain ⟨v,h,w⟩ := timesList_spec (l.expand (fun p => serialExponent 3 (tag p))).ret
      (r.expand (fun p => serialExponent 3 (tag p))).ret
    simp [expand,poly,terms,work,v,h,w,il,ir,Nat.add_assoc]

def compare (e : Point → ℕ) (E : Expr) : TimeM ℕ Ordering := do
  let terms ← E.expand e
  sign terms

theorem compare_spec (E : Expr) (tag : Point → ℕ) :
    let result := E.compare (fun p => serialExponent 3 (tag p))
    result.time ≤ E.work + (2*E.terms+3)*E.terms+2 ∧
    ∀ᶠ η in PositiveLimit, HasSign result.ret ((E.poly tag).eval η) := by
  obtain ⟨he,len,hw⟩ := E.expand_spec tag
  let xs := (E.expand (fun p => serialExponent 3 (tag p))).ret
  have cost := sign_cost xs
  have spec := sign_correct xs
  dsimp [xs] at cost spec
  rw [he] at spec
  rw [len] at cost
  exact ⟨by simp [compare,hw]; omega, spec⟩

end Expr
end DCH.Perturb.Sparse
