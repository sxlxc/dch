module

public import DCH.Perturb.Machine.NormalizedKey
import Mathlib.Tactic

/-! The actual finite comparator for interval-tree separators. Both keys in
a separator are normalized before averaging, including infinite sentinels.
The four sign corrections and final rational comparison all run on one heap. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Keys
open PointerMachine Filter Workspace IntervalTree.Sentinels
open Kind

inductive Cut (P : ℕ)
  | key (i : Fin P)
  | separator (i j : Fin P)
  deriving Fintype,DecidableEq

def Kind.Ratio.mid (a b : Ratio P) : Ratio P :=
  ⟨(a.num.mul b.den).add (b.num.mul a.den),((.scalar (.const 2) : Form P).mul a.den).mul b.den⟩
def Kind.Ratio.test (a b : Ratio P) := (a.num.mul b.den).sub (b.num.mul a.den)

def Cut.form (k : Fin P→Kind P) : Cut P→Ratio P
  | .key i => (k i).normalized i
  | .separator i j => ((k i).normalized i).mid ((k j).normalized j)

def Cut.logical (k : Fin P→Kind P) (r : Operands P) (valid : ∀ i,(k i).valid r) : Cut P → Symbolic.Coord
  | .key i => .key ((k i).atom r (valid i))
  | .separator i j => .separator ((k i).atom r (valid i)) ((k j).atom r (valid j))

theorem Cut.value (c : Cut P) (k : Fin P→Kind P) (r : Operands P) (valid : ∀ i,(k i).valid r) (tag : Point→ℕ) :
    let z := calculated (fun j => (k j).raw) r tag
    let a := c.form k
    ∀ᶠ η in PositiveLimit, 0 < atValue a.den z tag η ∧
      atValue a.num z tag η / atValue a.den z tag η=(c.logical k r valid).value tag η := by
  let z := calculated (fun j => (k j).raw) r tag
  cases c with
  | key i => exact Kind.normalized_value k r tag i (valid i)
  | separator i j =>
    filter_upwards [Kind.normalized_value k r tag i (valid i),Kind.normalized_value k r tag j (valid j)] with η left right
    obtain ⟨lp,lv⟩ := left
    obtain ⟨rp,rv⟩ := right
    dsimp only [form,logical,Symbolic.Coord.value,Ratio.mid]
    simp only [at_add,at_mul,at_scalar,PointerMachine.Expr.eval,←lv,←rv]
    constructor
    · positivity
    · field_simp

def predicate (k : Fin P→Kind P) (a b : Cut P) : Form P := (a.form k).test (b.form k)
def pretests (k : Fin P→Kind P) (i : Fin P) := (k i).raw

/-- The clock includes following every supplied record path, computing all
absolute-value signs and comparing the normalized keys on one fixed program. -/
theorem compare (k : Fin P→Kind P) (a b : Cut P) (r : Operands P) (tag : Point→ℕ)
    (valid : ∀ i,(k i).valid r) (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i)))
    (paths : Fin (arity P)→Binding A F) (s : Store (extent (pretests k) (predicate k a b)+(A+P)) F)
    (read : ∀ i,(paths i).value (external s) s.heap=some (.scalar (r.values i))) :
    ∃ t o, (composite (pretests k) (predicate k a b) paths).Runs s t
      (compositeClock (pretests k) (predicate k a b) paths) s.size ∧ t.heap=s.heap ∧ external t=external s ∧
      t.reg (output _ _ ((one_lt (predicate k a b)).trans_le (le_max_left ..)))=.scalar (encode o) ∧
      ∀ᶠ η in PositiveLimit, HasSign o ((a.logical k r valid).value tag η-(b.logical k r valid).value tag η) := by
  obtain ⟨t,o,run,he,preserved,ans,correct⟩ := composite_run (pretests k) (predicate k a b) paths r tag ex s read
  refine ⟨t,o,run,he,preserved,ans,?_⟩
  filter_upwards [correct,a.value k r valid tag,b.value k r valid tag] with η sg av bv
  let z := calculated (pretests k) r tag
  let x := a.form k
  let y := b.form k
  obtain ⟨ap,ae⟩ := av
  obtain ⟨bp,be⟩ := bv
  change HasSign o (atValue (x.test y) z tag η) at sg
  have expr : atValue (x.test y) z tag η=atValue x.num z tag η*atValue y.den z tag η-atValue y.num z tag η*atValue x.den z tag η := by
    simp [Ratio.test,Form.sub,atValue,Form.instantiate,Sparse.Expr.number,Sparse.Expr.poly,PointerMachine.Expr.eval,sub_eq_add_neg]
  rw [expr] at sg
  rw [←ae,←be]
  cases o with
  | lt => exact sub_neg.mpr ((div_lt_div_iff₀ ap bp).mpr (sub_neg.mp sg))
  | eq => exact sub_eq_zero.mpr ((div_eq_div_iff ap.ne' bp.ne').mpr (sub_eq_zero.mp sg))
  | gt => exact sub_pos.mpr ((div_lt_div_iff₀ bp ap).mpr (sub_pos.mp sg))

/-- The bound is uniform over every leaf/separator layout at fixed
arity and a fixed set of paths into caller records. -/
theorem bound (P : ℕ) (paths : Fin (arity P)→Binding A F) : ∃ M : ℕ, ∀ (k : Fin P→Kind P) (a b : Cut P),
    compositeClock (pretests k) (predicate k a b) paths≤M := by
  classical
  let cost := fun p : (Fin P→Kind P) × Cut P × Cut P => compositeClock (pretests p.1) (predicate p.1 p.2.1 p.2.2) paths
  exact ⟨Finset.univ.sup cost,fun k a b => Finset.le_sup (f:=cost) (Finset.mem_univ (k,a,b))⟩

end DCH.Perturb.Sparse.Physical.Template.Keys
