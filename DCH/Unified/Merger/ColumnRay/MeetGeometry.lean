module
public import DCH.Unified.Merger.ColumnRay.RoofSign
public import DCH.Unified.Merger.ColumnRay.Vertical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open Filter DisjointCoreFront
def meet (q : Query) (τ : Params) :=
  homMeet (q.a.eval τ) (q.b.eval τ) (q.c.eval τ) (q.d.eval τ)

def Intersection (q : Query) (τ : Params) (z : Point) :=
  (meet q τ).2.2 ≠ 0 ∧ ((meet q τ).1 / (meet q τ).2.2,
    (meet q τ).2.1 / (meet q τ).2.2) = z

theorem onLine {a b z : Point} (h : z ∈ segment ℝ a b) : orientReal a b z = 0 := by
  obtain ⟨i,j,_,_,e,rfl⟩ := h
  simp only [orientReal,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show i = 1-j by linarith];ring

theorem intersection {q : Query} {τ : Params} {z : Point}
    (a : z ∈ segment ℝ (q.a.eval τ) (q.b.eval τ))
    (b : z ∈ segment ℝ (q.c.eval τ) (q.d.eval τ)) (den : (meet q τ).2.2 ≠ 0) :
    Intersection q τ z := by
  have l := onLine a
  have r := onLine b
  unfold orientReal at l r
  refine ⟨den,Prod.ext ((div_eq_iff den).mpr ?_) ((div_eq_iff den).mpr ?_)⟩
  · simp only [meet,homMeet,homLine,homCross]
    linear_combination ((q.b.eval τ).1-(q.a.eval τ).1)*r -
      ((q.d.eval τ).1-(q.c.eval τ).1)*l
  simp only [meet,homMeet,homLine,homCross]
  linear_combination ((q.b.eval τ).2-(q.a.eval τ).2)*r -
    ((q.d.eval τ).2-(q.c.eval τ).2)*l

def XSign (w : Bool) (q : Query) (τ : Params) (v : Loc) :=
  if w then Perturb.HasSign (decidePred polyCmpX ![q.c.point,v.point])
    ((q.c.eval τ).1 - (v.eval τ).1)
  else let args := ![q.a.point,q.b.point,q.c.point,q.d.point,v.point]
       Perturb.HasSign (decidePred polyMeetXVsPt args)
         (evalPoly polyMeetXVsPt (fun i => (args i).eval τ))

def SideSign (w : Bool) (q : Query) (τ : Params) (a b : Loc) :=
  if w then Perturb.HasSign (sign true q a b) (orientReal (a.eval τ) (b.eval τ) (q.c.eval τ))
  else let args := ![a.point,b.point,q.a.point,q.b.point,q.c.point,q.d.point]
       Perturb.HasSign (sign false q a b) (evalPoly polySideOfMeet (fun i => (args i).eval τ))

theorem signs (w : Bool) (q : Query) (v : Window) :
    ∀ᶠ τ in levels, (∀ a ∈ v.all, XSign w q τ a) ∧ SideSign w q τ v.l v.r := by
  apply Filter.Eventually.and
  · apply (Filter.eventually_all_finite v.all.finite_toSet).mpr
    intro a _
    cases w
    · exact decidePred_sound polyMeetXVsPt ![q.a.point,q.b.point,q.c.point,q.d.point,a.point]
    filter_upwards [decidePred_sound polyCmpX ![q.c.point,a.point]] with τ h
    rw [eval_polyCmpX] at h;exact h
  cases w
  · exact decidePred_sound polySideOfMeet
      ![v.l.point,v.r.point,q.a.point,q.b.point,q.c.point,q.d.point]
  filter_upwards [decidePred_sound polyOrient ![v.l.point,v.r.point,q.c.point]] with τ h
  rw [eval_polyOrient] at h;exact h

variable {q : Query} {τ : Params} {z : Point} {a b : Loc} {w : Bool}

theorem test_iff (geo : if w then q.c.eval τ = z else Intersection q τ z)
    (h : XSign w q τ a) : test w q a = true ↔ (a.eval τ).1 ≤ z.1 := by
  cases w
  · obtain ⟨den,rfl⟩ := (show Intersection q τ z from geo)
    simp only [XSign,Bool.false_eq_true,↓reduceIte] at h
    rw [eval_polyMeetXVsPt (fun i => (![q.a.point,q.b.point,q.c.point,q.d.point,a.point] i).eval τ) den] at h
    exact (accepts_scaled h den false).trans sub_nonneg
  obtain rfl := (show q.c.eval τ = z from geo)
  exact (accepts_sign (show Perturb.HasSign _ _ from h) false).trans sub_nonneg

theorem sign_iff (geo : if w then q.c.eval τ = z else Intersection q τ z)
    (h : SideSign w q τ a b) : Perturb.HasSign (sign w q a b) (orientReal (a.eval τ) (b.eval τ) z) := by
  cases w
  · obtain ⟨den,rfl⟩ := (show Intersection q τ z from geo)
    simp only [SideSign,Bool.false_eq_true,↓reduceIte] at h
    rw [eval_polySideOfMeet (fun i => (![a.point,b.point,q.a.point,q.b.point,q.c.point,q.d.point] i).eval τ) den] at h
    change Perturb.HasSign (sign false q a b) (_ * (meet q τ).2.2 ^ 2) at h
    have pos := sq_pos_of_ne_zero den
    cases e : sign false q a b <;> rw [e] at h
    · exact neg_of_mul_neg_left h pos.le
    · exact (mul_eq_zero.mp h).resolve_right pos.ne'
    exact pos_of_mul_pos_left h pos.le
  obtain rfl := (show q.c.eval τ = z from geo);exact h

end DCH.Unified.Merger.ColumnRay.Exact
