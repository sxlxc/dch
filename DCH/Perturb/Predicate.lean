module

public import DCH.Perturb.Expression
import Mathlib.Tactic

/-! Homogeneous predicates for the constructed points described in §7.
Every auxiliary location names the two defining input-pair lines (or a
vertical line through an input). Reading an old location uses these same
records. The number of terms depends only on this construction depth. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Sparse Filter Polynomial
open scoped Polynomial

namespace Sparse.Expr

def depth : Expr → ℕ
  | .scalar _ | .ordinate _ => 0
  | .add l r | .mul l r => max l.depth r.depth + 1

def bound : ℕ → ℕ
  | 0 => 4
  | n+1 => 10*(bound n+1)^2

theorem bound_succ (n : ℕ) : bound n ≤ bound (n+1) := by
  rw [bound]; nlinarith

theorem size_bound (E : Expr) : E.terms ≤ bound E.depth ∧ E.work ≤ bound E.depth := by
  have mono : Monotone bound := monotone_nat_of_le_succ bound_succ
  induction E with
  | scalar x => change 1 ≤ 4 ∧ 1 ≤ 4; decide
  | ordinate p => change 3 ≤ 4 ∧ 4 ≤ 4; decide
  | add l r il ir =>
    have hl := mono (le_max_left l.depth r.depth)
    have hr := mono (le_max_right l.depth r.depth)
    simp only [depth,terms,work,bound]
    constructor <;> nlinarith [il.1,ir.1,il.2,ir.2]
  | mul l r il ir =>
    have hl := mono (le_max_left l.depth r.depth)
    have hr := mono (le_max_right l.depth r.depth)
    have hm := Nat.mul_le_mul (il.1.trans hl) (ir.1.trans hr)
    have hc := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (ir.1.trans hr)) 2) (il.1.trans hl)
    simp only [depth,terms,work,bound]
    constructor <;> nlinarith [il.2,ir.2]

def signBudget (d : ℕ) := bound d + (2*bound d+3)*bound d+2

theorem compare_cost_of_depth (E : Expr) {d : ℕ} (h : E.depth ≤ d) (tag : Point → ℕ) :
    (E.compare (fun p => serialExponent 3 (tag p))).time ≤ signBudget d := by
  have hb := (monotone_nat_of_le_succ bound_succ) h
  obtain ⟨ht,hw⟩ := size_bound E
  have hp := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (ht.trans hb)) 3) (ht.trans hb)
  exact (E.compare_spec tag).1.trans (by unfold signBudget; omega)

def number (E : Expr) (tag : Point → ℕ) (η : ℝ) := (E.poly tag).eval η

@[simp] theorem number_sub (l r : Expr) (tag : Point → ℕ) (η : ℝ) :
    (l.sub r).number tag η = l.number tag η - r.number tag η := by
  simp [sub,number,poly,sub_eq_add_neg]

end Sparse.Expr

namespace Predicate

structure Triple (α : Type*) where
  x : α
  y : α
  w : α

def Triple.value (v : Triple Expr) (tag : Point → ℕ) (η : ℝ) : Triple ℝ :=
  ⟨v.x.number tag η,v.y.number tag η,v.w.number tag η⟩

def Triple.Bounded (v : Triple Expr) (d : ℕ) :=
  v.x.depth ≤ d ∧ v.y.depth ≤ d ∧ v.w.depth ≤ d

def cross (u v : Triple Expr) : Triple Expr :=
  ⟨(u.y.mul v.w).sub (u.w.mul v.y), (u.w.mul v.x).sub (u.x.mul v.w),
    (u.x.mul v.y).sub (u.y.mul v.x)⟩

theorem cross_bound {u v : Triple Expr} {d : ℕ} (hu : u.Bounded d) (hv : v.Bounded d) :
    (cross u v).Bounded (d+3) := by
  obtain ⟨hx,hy,hw⟩ := hu
  obtain ⟨hx',hy',hw'⟩ := hv
  simp [cross,Triple.Bounded,Expr.sub,Expr.depth]
  omega

def input (p : Point) : Triple Expr := ⟨.scalar p.1,.ordinate p,.scalar 1⟩

inductive Line
  | pair (a b : Point)
  | vertical (a : Point)

def Line.form : Line → Triple Expr
  | .pair a b => cross (input a) (input b)
  | .vertical a => ⟨.scalar 1,.scalar 0,.scalar (-a.1)⟩

theorem Line.form_bound (l : Line) : l.form.Bounded 3 := by
  cases l with
  | pair a b => exact cross_bound (d := 0) ⟨by rfl,by rfl,by rfl⟩ ⟨by rfl,by rfl,by rfl⟩
  | vertical a => simp [form,Triple.Bounded,Expr.depth]

inductive Site
  | record (p : Point)
  | meet (l r : Line)

def Site.form : Site → Triple Expr
  | .record p => input p
  | .meet l r => cross l.form r.form

theorem Site.form_bound (s : Site) : s.form.Bounded 6 := by
  cases s with
  | record p => simp [form,input,Triple.Bounded,Expr.depth]
  | meet l r => exact cross_bound l.form_bound r.form_bound

def affine (v : Triple ℝ) : Point := (v.x/v.w,v.y/v.w)

def liesOn (l : Triple ℝ) (p : Point) : Prop := l.x*p.1 + l.y*p.2 + l.w = 0

private theorem cross_value (u v : Triple Expr) (tag : Point → ℕ) (η : ℝ) :
    (cross u v).value tag η =
      let a := u.value tag η
      let b := v.value tag η
      ⟨a.y*b.w-a.w*b.y,a.w*b.x-a.x*b.w,a.x*b.y-a.y*b.x⟩ := by
  simp [cross,Triple.value,Expr.number,Expr.sub,Expr.poly,sub_eq_add_neg]

theorem meet_incident (l r : Line) (tag : Point → ℕ) (η : ℝ)
    (finite : ((Site.meet l r).form.value tag η).w ≠ 0) :
    let z := affine ((Site.meet l r).form.value tag η)
    liesOn (l.form.value tag η) z ∧ liesOn (r.form.value tag η) z := by
  simp only [Site.form,cross_value] at finite ⊢
  dsimp only [affine,liesOn]
  generalize hden : (l.form.value tag η).x * (r.form.value tag η).y -
    (l.form.value tag η).y * (r.form.value tag η).x = den at *
  constructor <;> field_simp [finite] <;> rw [← hden] <;> ring

theorem pair_incident (a b : Point) (tag : Point → ℕ) (η : ℝ) :
    let l := (Line.pair a b).form.value tag η
    liesOn l (lift (serialError tag) η a) ∧ liesOn l (lift (serialError tag) η b) := by
  simp only [Line.form,cross_value]
  simp only [input,Triple.value,Expr.number,Expr.poly,eval_C,serialHeight_eval,liesOn,mul_one,one_mul]
  dsimp [lift]
  constructor <;> ring

/-- Oriented affine side, invariant in sign under rescaling the point. -/
def side (l : Line) (p : Site) : Expr :=
  let a := l.form
  let b := p.form
  (((a.x.mul b.x).add (a.y.mul b.y)).add (a.w.mul b.w)).mul b.w

theorem side_value (l : Line) (p : Site) (tag : Point → ℕ) (η : ℝ)
    (finite : (p.form.value tag η).w ≠ 0) :
    let a := l.form.value tag η
    let b := p.form.value tag η
    (side l p).number tag η = (a.x*(affine b).1+a.y*(affine b).2+a.w)*b.w^2 := by
  simp only [side,Expr.number,Expr.poly,eval_add,eval_mul,affine,Triple.value] at finite ⊢
  dsimp [Expr.number] at *
  field_simp

/-- Compare either coordinate of two finite locations with arbitrary signs
of their homogeneous denominators. -/
def coordinate (y : Bool) (p q : Site) : Expr :=
  let a := p.form
  let b := q.form
  let u := if y then a.y else a.x
  let v := if y then b.y else b.x
  (((u.mul b.w).sub (v.mul a.w)).mul a.w).mul b.w

theorem coordinate_value (y : Bool) (p q : Site) (tag : Point → ℕ) (η : ℝ)
    (hp : (p.form.value tag η).w ≠ 0) (hq : (q.form.value tag η).w ≠ 0) :
    let a := p.form.value tag η
    let b := q.form.value tag η
    let proj := fun t : Point => if y then t.2 else t.1
    (coordinate y p q).number tag η = (proj (affine a)-proj (affine b))*(a.w*b.w)^2 := by
  cases y <;> simp only [coordinate,Bool.false_eq_true,ite_false,ite_true,Expr.number,Expr.sub,Expr.poly,
    eval_add,eval_mul,eval_C,affine,Triple.value] at hp hq ⊢ <;> dsimp [Expr.number] at * <;>
    field_simp <;> ring

theorem predicate_depth (l : Line) (p q : Site) (y : Bool) :
    (side l p).depth ≤ 10 ∧ (coordinate y p q).depth ≤ 11 := by
  obtain ⟨ax,ay,aw⟩ := l.form_bound
  obtain ⟨px,py,pw⟩ := p.form_bound
  obtain ⟨qx,qy,qw⟩ := q.form_bound
  cases y <;> simp [side,coordinate,Expr.sub,Expr.depth] <;> omega

end Predicate
end DCH.Perturb
