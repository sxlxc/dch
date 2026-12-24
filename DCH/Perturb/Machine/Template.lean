module

public import DCH.Perturb.Machine.CompiledSign
import Mathlib.Tactic

/-! Static templates for serially perturbed geometric predicates. A template
names operand positions, so the same finite instruction table is used for
every history of coordinates and tags. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template
open PointerMachine Polynomial Filter
open scoped Polynomial

abbrev arity (P : ℕ) := P+(P+(P+P))
abbrev RealExpr (P : ℕ) := PointerMachine.Expr (Fin (arity P))
def xField (i : Fin P) : Fin (arity P) := Fin.castAdd _ i
def yField (i : Fin P) : Fin (arity P) := Fin.natAdd _ (Fin.castAdd _ i)
def powerField (i : Fin P) : Fin (arity P) := Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ i))
def scalarField (i : Fin P) : Fin (arity P) := Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ i))

structure Operands (P : ℕ) where
  point : Fin P → Point
  power : Fin P → ℕ
  scalar : Fin P → ℝ

def Operands.values (r : Operands P) : Fin (arity P) → ℝ :=
  Fin.addCases (fun i => (r.point i).1) (Fin.addCases (fun i => (r.point i).2) (Fin.addCases (fun i => (r.power i : ℝ)) r.scalar))

inductive Power (P : ℕ) where
  | const (n : ℕ)
  | var (i : Fin P)
  | add (a b : Power P)

def Power.value (r : Operands P) : Power P → ℕ
  | .const n => n
  | .var i => r.power i
  | .add a b => a.value r+b.value r

def Power.code : Power P → RealExpr P
  | .const n => .const n
  | .var i => .var (powerField i)
  | .add a b => .binary .add a.code b.code

theorem Power.correct (r : Operands P) (e : Power P) : e.code.eval r.values=(e.value r : ℝ) := by
  induction e <;> simp_all [code,value,PointerMachine.Expr.eval,Arithmetic.eval,powerField,Operands.values]

structure Monomial (P : ℕ) where
  exponent : Power P
  coefficient : RealExpr P

def Monomial.value (r : Operands P) (t : Monomial P) : Term := (t.exponent.value r,t.coefficient.eval r.values)
def Monomial.mul (s t : Monomial P) : Monomial P := ⟨s.exponent.add t.exponent,.binary .mul s.coefficient t.coefficient⟩

private theorem row (r : Operands P) (a : Monomial P) (xs : List (Monomial P)) :
    polynomial ((xs.map (a.mul ·)).map (Monomial.value r)) =
      monomial (a.value r).1 (a.value r).2 * polynomial (xs.map (Monomial.value r)) := by
  induction xs with
  | nil => simp [polynomial]
  | cons b xs ih =>
    simp [polynomial,Monomial.value,Monomial.mul,Power.value,PointerMachine.Expr.eval,Arithmetic.eval,mul_add,monomial_mul_monomial] at ih ⊢
    exact ih

private theorem product (r : Operands P) (xs ys : List (Monomial P)) :
    polynomial ((xs.flatMap (fun a => ys.map (a.mul ·))).map (Monomial.value r)) =
      polynomial (xs.map (Monomial.value r)) * polynomial (ys.map (Monomial.value r)) := by
  induction xs with
  | nil => simp [polynomial]
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,polynomial_append,row,ih,List.map_cons,polynomial,add_mul]

inductive Form (P : ℕ)
  | scalar (x : RealExpr P)
  | ordinate (i : Fin P)
  | add (left right : Form P)
  | mul (left right : Form P)

namespace Form

def sub (l r : Form P) := l.add ((scalar (.const (-1))).mul r)

def expand : Form P → List (Monomial P)
  | .scalar e => [⟨.const 0,e⟩]
  | .ordinate i => [⟨.const 0,.var (yField i)⟩,⟨.const 2,.binary .mul (.var (xField i)) (.var (xField i))⟩,⟨.var i,.const 1⟩]
  | .add l r => l.expand++r.expand
  | .mul l r => l.expand.flatMap (fun a => r.expand.map (a.mul ·))

def instantiate (r : Operands P) : Form P → Sparse.Expr
  | .scalar e => .scalar (e.eval r.values)
  | .ordinate i => .ordinate (r.point i)
  | .add l q => (l.instantiate r).add (q.instantiate r)
  | .mul l q => (l.instantiate r).mul (q.instantiate r)

theorem expand_correct (E : Form P) (r : Operands P) (tag : Point → ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i))) :
    polynomial (E.expand.map (Monomial.value r))=(E.instantiate r).poly tag := by
  induction E with
  | scalar e => simp [expand,instantiate,Sparse.Expr.poly,polynomial,Monomial.value,Power.value]
  | ordinate i =>
    simp [expand,instantiate,Sparse.Expr.poly,serialHeight,polynomial,Monomial.value,Power.value,PointerMachine.Expr.eval,
      Arithmetic.eval,xField,yField,Operands.values,ex,← C_mul_X_pow_eq_monomial,← pow_two,add_assoc]
  | add l q il iq => simp only [expand,instantiate,Sparse.Expr.poly,List.map_append,polynomial_append,il,iq]
  | mul l q il iq => simp only [expand,instantiate,Sparse.Expr.poly,product,il,iq]

def table (E : Form P) : Table E.expand.length (arity P) :=
  ⟨fun i => E.expand[i].exponent.code,fun i => E.expand[i].coefficient⟩

/-- Compile one expression shape once. Coordinates, arbitrary real parameters
and the current stored exponents are supplied as ordinary scalar operands. -/
theorem native (E : Form P) (r : Operands P) (tag : Point→ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i)))
    (s : Store (ScalarBank.registers E.expand.length (arity P) E.table.cap) F) (ty : ScalarBank.Typed r.values s) :
    ∃ t o, (E.table.routine F).Runs s t E.table.clock s.size ∧ t.heap=s.heap ∧ ScalarBank.Typed r.values t ∧
      t.reg (ScalarBank.slot _ _ (tmp E.expand.length 1))=.scalar (encode o) ∧
      ∀ᶠ η in PositiveLimit, HasSign o (((E.instantiate r).poly tag).eval η) := by
  let k := fun i : Fin E.expand.length => E.expand[i].exponent.value r
  obtain ⟨t,o,run,he,typed,out,correct⟩ := E.table.compare r.values k (fun i => Power.correct r _) s ty
  refine ⟨t,o,run,he,typed,out,?_⟩
  rw [← E.expand_correct r tag ex]
  have all : (List.finRange E.expand.length).map (fun i => (k i,(E.table.coeff i).eval r.values)) = E.expand.map (Monomial.value r) := by
    calc
      _ = ((List.finRange E.expand.length).map (fun i => E.expand[i.val])).map (Monomial.value r) := by
        rw [List.map_map]; rfl
      _ = _ := congrArg (List.map (Monomial.value r)) (List.map_getElem_finRange E.expand)
  simpa only [all] using correct

end Form
end DCH.Perturb.Sparse.Physical.Template
