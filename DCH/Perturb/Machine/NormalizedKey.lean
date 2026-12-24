module

public import DCH.Perturb.Machine.Composite
public import DCH.IntervalTree.EncodedPredicate
import Mathlib.Tactic

/-! Division-free physical predicates for normalized historical crossing
keys, arbitrary real probes, and both permanent sentinels. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Keys
open PointerMachine Filter Workspace IntervalTree.Sentinels
open scoped Polynomial

inductive Kind (P : ℕ)
  | bottom
  | top
  | realArg (i : Fin P)
  | zero
  | crossing (a b : Fin P)
  deriving Fintype,DecidableEq

namespace Kind

def valid (r : Operands P) : Kind P → Prop
  | .crossing a b => (r.point a).1 < (r.point b).1
  | _ => True

def atom (r : Operands P) (k : Kind P) (ok : k.valid r) : Symbolic.Atom :=
  match k with
  | .bottom => .bottom
  | .top => .top
  | .zero => .finite (.scalar 0)
  | .realArg i => .finite (.scalar (r.point i).2)
  | .crossing a b => Symbolic.crossing ⟨r.point a,r.point b,ok⟩

private theorem atom_bottom {k : Kind P} {r : Operands P} (ok : k.valid r) (e : k=.bottom) :
    k.atom r ok=.bottom := by subst k;rfl
private theorem atom_top {k : Kind P} {r : Operands P} (ok : k.valid r) (e : k=.top) :
    k.atom r ok=.top := by subst k;rfl

def raw : Kind P → Form P
  | .crossing a b => (Form.ordinate b).sub (.ordinate a)
  | .realArg i => .scalar (.var (yField i))
  | _ => .scalar (.const 0)

def delta : Kind P → RealExpr P
  | .crossing a b => .binary .sub (.var (xField b)) (.var (xField a))
  | _ => .const 1

structure Ratio (P : ℕ) where
  num : Form P
  den : Form P

def normalized (i : Fin P) (k : Kind P) : Ratio P :=
  match k with
  | .bottom => ⟨.scalar (.const (-1)),.scalar (.const 1)⟩
  | .top => ⟨.scalar (.const 1),.scalar (.const 1)⟩
  | _ => ⟨k.raw,(.scalar k.delta : Form P).add ((.scalar (.var (scalarField i)) : Form P).mul k.raw)⟩

def atValue (e : Form P) (r : Operands P) (tag : Point→ℕ) (η : ℝ) := (e.instantiate r).number tag η

@[simp] theorem at_add (a b : Form P) (r : Operands P) (tag) (η) :
    atValue (a.add b) r tag η=atValue a r tag η+atValue b r tag η := by simp [atValue,Form.instantiate,Sparse.Expr.number,Sparse.Expr.poly]
@[simp] theorem at_mul (a b : Form P) (r : Operands P) (tag) (η) :
    atValue (a.mul b) r tag η=atValue a r tag η*atValue b r tag η := by simp [atValue,Form.instantiate,Sparse.Expr.number,Sparse.Expr.poly]
@[simp] theorem at_scalar (v : RealExpr P) (r : Operands P) (tag) (η) :
    atValue (.scalar v) r tag η=v.eval r.values := by simp [atValue,Form.instantiate,Sparse.Expr.number,Sparse.Expr.poly]
private theorem regular (k : Kind P) (i : Fin P) (lo : k≠.bottom) (hi : k≠.top) :
    k.normalized i=⟨k.raw,(.scalar k.delta : Form P).add ((.scalar (.var (scalarField i)) : Form P).mul k.raw)⟩ := by
  cases k <;> simp_all [normalized]

private theorem abs_sign (o : Ordering) {v : ℝ} (hs : HasSign o v) : encode o*v=|v| := by
  cases o with
  | lt => simp [encode,abs_of_neg hs]
  | eq => simp [show v=0 from hs]
  | gt => simp [encode,abs_of_pos hs]

private theorem normalized_eq (x d : ℝ) (h : 0<d) : x/(d+|x|)=finite (x/d) := by
  have hd : 0<d+|x| := add_pos_of_pos_of_nonneg h (abs_nonneg _)
  have hw : 0<1+|x|/d := by positivity
  simp only [finite,abs_div,abs_of_pos h]
  field_simp

private theorem raw_stable (k : Kind P) (r : Operands P) (f : Fin P→ℝ) :
    k.raw.instantiate {r with scalar:=f}=k.raw.instantiate r := by
  cases k <;> simp [raw,Form.sub,Form.instantiate,PointerMachine.Expr.eval,yField,Operands.values]

private theorem delta_pos (k : Kind P) (r : Operands P) (ok : k.valid r) : 0<k.delta.eval r.values := by
  cases k <;> simp_all [valid,delta,xField,PointerMachine.Expr.eval,Arithmetic.eval,Operands.values]

private theorem atom_finite (k : Kind P) (r : Operands P) (ok : k.valid r) (tag : Point→ℕ) (η : ℝ)
    (lo : k≠.bottom) (hi : k≠.top) :
    (k.atom r ok).value tag η=finite (atValue k.raw r tag η/k.delta.eval r.values) := by
  cases k with
  | bottom | top => contradiction
  | zero | realArg _ =>
    simp [atom,Symbolic.Atom.value,atValue,raw,delta,Form.instantiate,Sparse.Expr.number,Sparse.Expr.poly,PointerMachine.Expr.eval,Operands.values,yField]
  | crossing a b =>
    simp [atom,Symbolic.crossing,Symbolic.Atom.value,HistoricalKey.Edge.form,raw,delta,atValue,
      Form.sub,Form.instantiate,Sparse.Expr.sub,Sparse.Expr.number,Sparse.Expr.poly,PointerMachine.Expr.eval,Arithmetic.eval,
      Operands.values,xField,div_eq_mul_inv]

theorem normalized_value (keys : Fin P→Kind P) (r : Operands P) (tag : Point→ℕ) (i : Fin P) (ok : (keys i).valid r) :
    let z := calculated (fun j => (keys j).raw) r tag
    let ratio := (keys i).normalized i
    ∀ᶠ η in PositiveLimit, 0 < atValue ratio.den z tag η ∧
      atValue ratio.num z tag η / atValue ratio.den z tag η=((keys i).atom r ok).value tag η := by
  let z := calculated (fun j => (keys j).raw) r tag
  have stable (j) : (keys j).raw.instantiate z=(keys j).raw.instantiate r := raw_stable ..
  have delta_eq (j) : (keys j).delta.eval z.values=(keys j).delta.eval r.values := by
    cases e : keys j <;> simp [delta,z,calculated,PointerMachine.Expr.eval,xField,Operands.values]
  filter_upwards [order_spec (keys i).raw r tag] with η value
  let k := keys i
  have m : encode (order k.raw r tag) * atValue k.raw z tag η = |atValue k.raw z tag η| := by
    apply abs_sign
    simpa only [atValue,k,stable,Sparse.Expr.number] using value
  have val : atValue k.raw z tag η=atValue k.raw r tag η := by simp only [atValue,k,stable]
  have ew : (z.values (scalarField i))=encode (order k.raw r tag) := by
    simp only [k,z,calculated,scalarField,Operands.values,Fin.addCases_right]
  change 0<atValue (k.normalized i).den z tag η ∧ atValue (k.normalized i).num z tag η/atValue (k.normalized i).den z tag η=(k.atom r ok).value tag η
  by_cases lo : k=.bottom
  · rw [atom_bottom ok lo];simp [lo,normalized,PointerMachine.Expr.eval,Symbolic.Atom.value]
  by_cases hi : k=.top
  · rw [atom_top ok hi];simp [hi,normalized,PointerMachine.Expr.eval,Symbolic.Atom.value]
  have form := regular k i lo hi
  have den : atValue (k.normalized i).den z tag η=k.delta.eval r.values + |atValue k.raw r tag η| := by
    rw [form]
    simp only [at_add,at_mul,at_scalar,PointerMachine.Expr.eval]
    rw [ew,m,val,delta_eq i]
  have num : atValue (k.normalized i).num z tag η=atValue k.raw r tag η := by rw [form];exact val
  change 0<atValue (k.normalized i).den z tag η ∧ _=_
  rw [den,num,atom_finite k r ok tag η lo hi]
  exact ⟨add_pos_of_pos_of_nonneg (delta_pos k r ok) (abs_nonneg _),normalized_eq _ _ (delta_pos k r ok)⟩

end Kind
end DCH.Perturb.Sparse.Physical.Template.Keys
