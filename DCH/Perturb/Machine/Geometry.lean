module

public import DCH.Perturb.Machine.Template
public import DCH.Perturb.Predicate
import Mathlib.Tactic

/-! The two homogeneous tests for the merger's input-defined and constructed
locations. The line and site constructors contain operand positions only.
All coordinates, including those of a retained historical endpoint, remain
run-time data. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Geometry
open PointerMachine Filter

def atInput (i : Fin P) : Predicate.Triple (Form P) := ⟨.scalar (.var (xField i)),.ordinate i,.scalar (.const 1)⟩
def cross (u v : Predicate.Triple (Form P)) : Predicate.Triple (Form P) :=
  ⟨(u.y.mul v.w).sub (u.w.mul v.y),(u.w.mul v.x).sub (u.x.mul v.w),(u.x.mul v.y).sub (u.y.mul v.x)⟩
def readTriple (r : Operands P) (a : Predicate.Triple (Form P)) : Predicate.Triple Sparse.Expr :=
  ⟨a.x.instantiate r,a.y.instantiate r,a.w.instantiate r⟩

@[simp] theorem read_input (i : Fin P) (r : Operands P) : readTriple r (atInput i)=Predicate.input (r.point i) := by
  simp [readTriple,atInput,Form.instantiate,Predicate.input,PointerMachine.Expr.eval,xField,Operands.values]

@[simp] theorem read_cross (a b : Predicate.Triple (Form P)) (r : Operands P) :
    readTriple r (cross a b)=Predicate.cross (readTriple r a) (readTriple r b) := rfl

inductive Line (P : ℕ)
  | pair (a b : Fin P)
  | vertical (a : Fin P)
  deriving DecidableEq,Fintype

def Line.eval (r : Operands P) : Line P → Predicate.Line
  | .pair a b => .pair (r.point a) (r.point b)
  | .vertical a => .vertical (r.point a)
def Line.form : Line P → Predicate.Triple (Form P)
  | .pair a b => cross (atInput a) (atInput b)
  | .vertical a => ⟨.scalar (.const 1),.scalar (.const 0),.scalar (.binary .sub (.const 0) (.var (xField a)))⟩

@[simp] theorem Line.read (r : Operands P) (l : Line P) : readTriple r l.form=(l.eval r).form := by
  cases l with
  | pair a b => simp [form,eval,Predicate.Line.form]
  | vertical a => simp [form,eval,Predicate.Line.form,readTriple,Form.instantiate,PointerMachine.Expr.eval,Arithmetic.eval,xField,Operands.values]

inductive Site (P : ℕ)
  | record (a : Fin P)
  | meet (a b : Line P)
  deriving DecidableEq,Fintype

def Site.eval (r : Operands P) : Site P → Predicate.Site
  | .record i => .record (r.point i)
  | .meet l q => .meet (l.eval r) (q.eval r)

def Site.form : Site P → Predicate.Triple (Form P)
  | .record i => atInput i
  | .meet l q => cross l.form q.form

@[simp] theorem Site.read (r : Operands P) (x : Site P) : readTriple r x.form=(x.eval r).form := by
  cases x <;> simp [form,eval,Predicate.Site.form]

def side (l : Line P) (p : Site P) : Form P :=
  let a := l.form
  let b := p.form
  (((a.x.mul b.x).add (a.y.mul b.y)).add (a.w.mul b.w)).mul b.w

def coordinate (y : Bool) (p q : Site P) : Form P :=
  let a := p.form
  let b := q.form
  let u := if y then a.y else a.x
  let v := if y then b.y else b.x
  (((u.mul b.w).sub (v.mul a.w)).mul a.w).mul b.w

theorem side_read (l : Line P) (p : Site P) (r : Operands P) :
    (side l p).instantiate r=Predicate.side (l.eval r) (p.eval r) := by
  simp only [side,Predicate.side,←l.read r,←p.read r]
  rfl

theorem coordinate_read (y : Bool) (p q : Site P) (r : Operands P) :
    (coordinate y p q).instantiate r=Predicate.coordinate y (p.eval r) (q.eval r) := by
  cases y <;> simp only [coordinate,Predicate.coordinate,←p.read r,←q.read r] <;> rfl

def Decides (E : Form P) (r : Operands P) (tag : Point→ℕ) (predicate : Sparse.Expr) (F : ℕ) :=
  ∀ s : Store (ScalarBank.registers E.expand.length (arity P) E.table.cap) F, ScalarBank.Typed r.values s →
    ∃ t o, (E.table.routine F).Runs s t E.table.clock s.size ∧ t.heap=s.heap ∧ ScalarBank.Typed r.values t ∧
      t.reg (ScalarBank.slot _ _ (tmp E.expand.length 1))=.scalar (encode o) ∧
      ∀ᶠ η in PositiveLimit, HasSign o (predicate.number tag η)

/-- Every line-side and either-coordinate comparison on the bounded family
of constructed sites is a genuine finite arithmetic pointer-machine run. -/
theorem native_predicates (l : Line P) (p q : Site P) (y : Bool) (r : Operands P) (tag : Point→ℕ) (F : ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i))) :
    Decides (side l p) r tag (Predicate.side (l.eval r) (p.eval r)) F ∧
    Decides (coordinate y p q) r tag (Predicate.coordinate y (p.eval r) (q.eval r)) F := by
  constructor
  · intro s ty
    simpa only [Sparse.Expr.number,side_read] using (side l p).native r tag ex s ty
  · intro s ty
    simpa only [Sparse.Expr.number,coordinate_read] using (coordinate y p q).native r tag ex s ty

/-- At fixed input arity all branches share one clock bound. The choice of
a record, pair line, vertical line, or an intersection has no run-time
dependence on the magnitudes of the coordinates or exponents. -/
theorem uniform (P : ℕ) : ∃ C : ℕ, ∀ (l : Line P) (p q : Site P) (y : Bool),
    (side l p).table.clock≤C ∧ (coordinate y p q).table.clock≤C := by
  classical
  let cost := fun a : Line P × Site P × Site P × Bool =>
    max (side a.1 a.2.1).table.clock (coordinate a.2.2.2 a.2.1 a.2.2.1).table.clock
  refine ⟨Finset.univ.sup cost,fun l p q y => ?_⟩
  have h := Finset.le_sup (f:=cost) (Finset.mem_univ (l,p,q,y))
  exact ⟨(le_max_left ..).trans h,(le_max_right ..).trans h⟩

end DCH.Perturb.Sparse.Physical.Template.Geometry
