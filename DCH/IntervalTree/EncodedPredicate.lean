module

public import DCH.Perturb.HistoricalKeys
public import DCH.IntervalTree.Sentinels
import Mathlib.Tactic

/-! Symbolic comparisons for the cached interval tree. A leaf remembers
the input records defining its crossing or a permanent sentinel. A routing
separator averages its neighboring *encoded* leaf values. It never averages
two previously constructed separators. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Perturb.Sparse Filter Cslib.Algorithms.Lean
open scoped Polynomial Topology

/-- Numerator and denominator of a bounded-depth rational predicate. -/
structure Fraction where
  num : Expr
  den : Expr

def Fraction.value (q : Fraction) (tag : Point → ℕ) (η : ℝ) :=
  q.num.number tag η / q.den.number tag η

def Fraction.Bounded (q : Fraction) (d : ℕ) := q.num.depth ≤ d ∧ q.den.depth ≤ d

def Fraction.positive (q : Fraction) (tag : Point → ℕ) (η : ℝ) :=
  0 < q.den.number tag η

def minus (p : Expr) := (.scalar (-1) : Expr).mul p

@[simp] theorem number_minus (p : Expr) (tag : Point → ℕ) (η : ℝ) :
    (minus p).number tag η = -p.number tag η := by
  simp [minus,Expr.number,Expr.poly]

@[simp] theorem number_scalar (v : ℝ) (tag : Point → ℕ) (η : ℝ) :
    (.scalar v : Expr).number tag η = v := by simp [Expr.number,Expr.poly]

@[simp] theorem number_add (p q : Expr) (tag : Point → ℕ) (η : ℝ) :
    (p.add q).number tag η = p.number tag η + q.number tag η := by simp [Expr.number,Expr.poly]

@[simp] theorem number_mul (p q : Expr) (tag : Point → ℕ) (η : ℝ) :
    (p.mul q).number tag η = p.number tag η * q.number tag η := by simp [Expr.number,Expr.poly]

def magnitude (s : Ordering) (q : Expr) := if s = .lt then minus q else q

theorem magnitude_spec (s : Ordering) {q : Expr} {tag : Point → ℕ} {η : ℝ}
    (hs : HasSign s (q.number tag η)) : (magnitude s q).number tag η = |q.number tag η| := by
  cases s with
  | lt => exact (number_minus ..).trans (abs_of_neg hs).symm
  | eq => simp [magnitude,abs_of_nonneg (le_of_eq (Eq.symm (show q.number tag η = 0 from hs)))]
  | gt => simp [magnitude,abs_of_nonneg (le_of_lt hs)]

def Fraction.mid (a b : Fraction) : Fraction :=
  ⟨(a.num.mul b.den).add (b.num.mul a.den), ((.scalar 2 : Expr).mul a.den).mul b.den⟩

theorem Fraction.mid_value (a b : Fraction) {tag : Point → ℕ} {η : ℝ} (pa : a.positive tag η)
    (pb : b.positive tag η) :
    (a.mid b).positive tag η ∧ (a.mid b).value tag η = (a.value tag η+b.value tag η)/2 := by
  unfold Fraction.positive at *
  simp only [mid,value,number_add,number_mul,number_scalar]
  exact ⟨by positivity,by field_simp [ne_of_gt pa,ne_of_gt pb]⟩

theorem Fraction.mid_bound {a b : Fraction} {d} (ha : a.Bounded d) (hb : b.Bounded d) :
    (a.mid b).Bounded (d+2) := by
  obtain ⟨an,ad⟩ := ha; obtain ⟨bn,bd⟩ := hb
  simp [mid,Bounded,Expr.depth]; omega

def Fraction.cross (a b : Fraction) : Expr := (a.num.mul b.den).sub (b.num.mul a.den)

theorem Fraction.cross_bound {a b : Fraction} {d} (ha : a.Bounded d) (hb : b.Bounded d) :
    (a.cross b).depth ≤ d+3 := by
  obtain ⟨an,ad⟩ := ha; obtain ⟨bn,bd⟩ := hb
  simp [cross,Expr.sub,Expr.depth]; omega

theorem Fraction.cross_sign (a b : Fraction) {tag : Point → ℕ} {η : ℝ} {s : Ordering}
    (ha : a.positive tag η) (hb : b.positive tag η) (hs : HasSign s ((a.cross b).number tag η)) :
    HasSign s (a.value tag η-b.value tag η) := by
  unfold Fraction.positive at ha hb
  simp only [cross,Expr.number_sub,number_mul] at hs
  cases s with
  | lt => exact sub_neg.mpr ((div_lt_div_iff₀ ha hb).mpr (sub_neg.mp hs))
  | eq => exact sub_eq_zero.mpr ((div_eq_div_iff ha.ne' hb.ne').mpr (sub_eq_zero.mp hs))
  | gt => exact sub_pos.mpr ((div_lt_div_iff₀ hb ha).mpr (sub_pos.mp hs))

/-- Read each defining record through its assigned perturbation exponent. -/
def sign (exp : Point → ℕ) (p : Expr) := p.compare exp

def powers (tag : Point → ℕ) (p : Point) := serialExponent 3 (tag p)

inductive Atom
  | bottom
  | top
  | finite (raw : Expr)

def Atom.value (a : Atom) (tag : Point → ℕ) (η : ℝ) : ℝ :=
  match a with
  | .bottom => -1
  | .top => 1
  | .finite p => Sentinels.finite (p.number tag η)

def Atom.form (a : Atom) (exp : Point → ℕ) : TimeM ℕ Fraction :=
  match a with
  | .bottom => ⟨⟨.scalar (-1),.scalar 1⟩,2⟩
  | .top => ⟨⟨.scalar 1,.scalar 1⟩,2⟩
  | .finite p =>
    let r := sign exp p
    ⟨⟨p,(.scalar 1 : Expr).add (magnitude r.ret p)⟩,r.time+4⟩

def Atom.Bounded (a : Atom) (d : ℕ) :=
  match a with
  | .finite p => p.depth ≤ d
  | _ => True

theorem Atom.sound (a : Atom) (tag : Point → ℕ) :
    let f := (a.form (powers tag)).ret
    ∀ᶠ η in PositiveLimit, f.positive tag η ∧ f.value tag η = a.value tag η := by
  cases a with
  | top | bottom => exact Eventually.of_forall (by intro η; norm_num [form,Fraction.positive,Fraction.value,value])
  | finite p =>
    filter_upwards [(p.compare_spec tag).2] with η hs
    have he := magnitude_spec _ (show HasSign (sign (powers tag) p).ret (p.number tag η) from hs)
    simp only [form,Fraction.positive,Fraction.value,number_add,number_scalar,he,value,Sentinels.finite]
    exact ⟨by positivity,trivial⟩

theorem Atom.bound {a : Atom} {d : ℕ} (ha : a.Bounded d) (tag : Point → ℕ) :
    let run := a.form (powers tag)
    run.time ≤ Expr.signBudget d+4 ∧ run.ret.Bounded (d+2) := by
  cases a with
  | top | bottom => simp [form,Fraction.Bounded,Expr.depth]
  | finite p =>
    have cost := p.compare_cost_of_depth ha tag
    change p.depth ≤ d at ha
    change _+4 ≤ _+4 ∧ p.depth ≤ d+2 ∧ _ ≤ _
    refine ⟨Nat.add_le_add_right cost _,by omega,?_⟩
    change ((.scalar 1 : Expr).add (magnitude _ p)).depth ≤ d+2
    simp only [Expr.depth,magnitude]
    split <;> simp [minus,Expr.depth] <;> omega

inductive Coord
  | key (a : Atom)
  | separator (left right : Atom)

def Coord.Bounded (c : Coord) (d : ℕ) :=
  match c with
  | .key a => a.Bounded d
  | .separator a b => a.Bounded d ∧ b.Bounded d

def Coord.value (c : Coord) (tag : Point → ℕ) (η : ℝ) :=
  match c with
  | .key a => a.value tag η
  | .separator a b => (a.value tag η+b.value tag η)/2

def Coord.form (c : Coord) (exp : Point → ℕ) : TimeM ℕ Fraction :=
  match c with
  | .key a => a.form exp
  | .separator a b =>
    let x := a.form exp
    let y := b.form exp
    ⟨x.ret.mid y.ret,x.time+y.time+6⟩

theorem Coord.sound (c : Coord) (tag : Point → ℕ) :
    let f := (c.form (powers tag)).ret
    ∀ᶠ η in PositiveLimit, f.positive tag η ∧ f.value tag η = c.value tag η := by
  cases c with
  | key a => exact a.sound tag
  | separator a b =>
    filter_upwards [a.sound tag,b.sound tag] with η ⟨pa,va⟩ ⟨pb,vb⟩
    obtain ⟨pos,val⟩ := Fraction.mid_value _ _ pa pb
    exact ⟨pos, val.trans (by rw [va,vb]; rfl)⟩

theorem Coord.bound {c : Coord} {d : ℕ} (hc : c.Bounded d) (tag : Point → ℕ) :
    let run := c.form (powers tag)
    run.time ≤ 2*Expr.signBudget d+14 ∧ run.ret.Bounded (d+4) := by
  cases c with
  | key a =>
    obtain ⟨h,hn,hd⟩ := a.bound hc tag
    exact ⟨by change (a.form _).time ≤ _; omega,by change (a.form (powers tag)).ret.num.depth ≤ d+4 ∧ (a.form (powers tag)).ret.den.depth ≤ d+4; omega⟩
  | separator a b =>
    obtain ⟨ha,hb⟩ := hc
    obtain ⟨atime,ab⟩ := a.bound ha tag
    obtain ⟨btime,bb⟩ := b.bound hb tag
    exact ⟨by change (a.form _).time+(b.form _).time+6 ≤ _; omega,Fraction.mid_bound ab bb⟩

def compare (exp : Point → ℕ) (a b : Coord) : TimeM ℕ Ordering :=
  let x := a.form exp
  let y := b.form exp
  let test := sign exp (x.ret.cross y.ret)
  ⟨test.ret,x.time+y.time+test.time+4⟩

def budget (d : ℕ) := 4*Expr.signBudget d+32+Expr.signBudget (d+7)

theorem compare_spec {a b : Coord} {d : ℕ} (ha : a.Bounded d) (hb : b.Bounded d) (tag : Point → ℕ) :
    let run := compare (powers tag) a b
    run.time ≤ budget d ∧
    ∀ᶠ η in PositiveLimit, HasSign run.ret (a.value tag η-b.value tag η) := by
  obtain ⟨atime,ab⟩ := a.bound ha tag
  obtain ⟨btime,bb⟩ := b.bound hb tag
  let test := ((a.form (powers tag)).ret.cross (b.form (powers tag)).ret)
  have cost := test.compare_cost_of_depth (d := d+7) (Fraction.cross_bound ab bb) tag
  change (test.compare (powers tag)).time ≤ Expr.signBudget (d+7) at cost
  refine ⟨by dsimp only [compare,budget,sign]; change (a.form _).time+(b.form _).time+(test.compare _).time+4 ≤ _; omega,?_⟩
  filter_upwards [a.sound tag,b.sound tag,(test.compare_spec tag).2] with η ⟨pa,va⟩ ⟨pb,vb⟩ hs
  rw [←va,←vb]
  exact Fraction.cross_sign _ _ pa pb hs

def crossing (e : HistoricalKey.Edge) : Atom := .finite e.form

theorem crossing_bound (e : HistoricalKey.Edge) : (crossing e).Bounded 3 := by
  simp [crossing,Atom.Bounded,HistoricalKey.Edge.form,Expr.depth,Expr.sub]

@[simp] theorem crossing_value (e : HistoricalKey.Edge) (tag : Point → ℕ) (η : ℝ) :
    (crossing e).value tag η = Sentinels.finite (e.value tag η) := by
  simp [crossing,Atom.value,e.form_value]

end DCH.IntervalTree.Sentinels.Symbolic
