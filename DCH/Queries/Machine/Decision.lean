module

public import DCH.Queries.Machine.Controller
import Mathlib.Tactic

/-! A finite decision tree over saved real expressions. Evaluation agrees
with the actual compiled comparisons even when the continuation performs
further chart calls. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace
open PointerMachine

inductive Decision (V : ℕ) (α : Type)
  | ret (value : α)
  | test (c : Relation) (a b : Scalar V) (yes no : Decision V α)

namespace Decision

def thenDo (d : Decision V α) (f : α → Decision V β) : Decision V β :=
  match d with
  | .ret x => f x
  | .test c a b yes no => .test c a b (yes.thenDo f) (no.thenDo f)

instance : Monad (Decision V) where
  pure := .ret
  bind := thenDo

def eval (v : Fin V → ℝ) : Decision V α → α
  | .ret x => x
  | .test c a b yes no => if c.test (a.eval v) (b.eval v) then yes.eval v else no.eval v

@[simp] theorem eval_pure (v : Fin V → ℝ) (x : α) : (pure x : Decision V α).eval v=x := rfl

@[simp] theorem eval_bind (v : Fin V → ℝ) (d : Decision V α) (f : α → Decision V β) :
    (d >>= f).eval v=(f (d.eval v)).eval v := by
  change (d.thenDo f).eval v=_
  induction d with
  | ret => rfl
  | test c a b yes no iy ih => cases h : c.test (a.eval v) (b.eval v) <;> simp [thenDo,eval,h,iy,ih]

def compare (c : Relation) (a b : Scalar V) : Decision V Bool := .test c a b (.ret true) (.ret false)

@[simp] theorem eval_compare (v : Fin V → ℝ) (c : Relation) (a b : Scalar V) :
    (compare c a b).eval v=c.test (a.eval v) (b.eval v) := by simp [compare,eval]

def lower (d : Decision (B+B) α) (k : α → Plan B) : Plan B :=
  match d with
  | .ret x => k x
  | .test c a b yes no => .test c a b (yes.lower k) (no.lower k)

theorem lower_result {S} (d : Decision (B+B) α) (k : α → Plan B) {v ans}
    (run : Plan.Evaluation S (d.lower k) v ans) : Plan.Evaluation S (k (d.eval v)) v ans := by
  induction d with
  | ret x => exact run
  | test c a b yes no iy ih =>
    cases run with
    | yes test run => simpa [eval,test] using iy run
    | no test run => simpa [eval,test] using ih run

def findSome (f : α → Decision V (Option β)) : List α → Decision V (Option β)
  | [] => pure none
  | x::xs => do
    match ← f x with
    | some y => return some y
    | none => findSome f xs

theorem findSome_result (v : Fin V → ℝ) (f : α → Decision V (Option β)) (g : γ → Option δ)
    (input : α → γ) (result : β → δ) (correct : ∀ x, ((f x).eval v).map result=g (input x)) (xs : List α) :
    ((findSome f xs).eval v).map result=(xs.map input).findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : (f x).eval v with
    | none =>
      have hg : g (input x)=none := by simpa [eq] using (correct x).symm
      simp [findSome,eq,hg,ih]
    | some y =>
      have hg : g (input x)=some (result y) := by simpa [eq] using (correct x).symm
      simp [findSome,eq,hg]

def filterMap (f : α → Decision V (Option β)) : List α → Decision V (List β)
  | [] => pure []
  | x::xs => do
    let a ← f x
    let rest ← filterMap f xs
    return a.toList++rest

theorem filterMap_result (v : Fin V → ℝ) (f : α → Decision V (Option β)) (g : α → Option γ)
    (result : β → γ) (correct : ∀ x, ((f x).eval v).map result=g x) (xs : List α) :
    ((filterMap f xs).eval v).map result=xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : (f x).eval v with
    | none =>
      have hg : g x=none := by simpa [eq] using (correct x).symm
      simp [filterMap,List.filterMap,eq,hg,ih]
    | some y =>
      have hg : g x=some (result y) := by simpa [eq] using (correct x).symm
      simp [filterMap,List.filterMap,eq,hg,ih]

end Decision

def minus (a b : Scalar V) := Expr.binary .sub a b
def times (a b : Scalar V) := Expr.binary .mul a b
def negate (a : Scalar V) := minus (.const 0) a

@[simp] theorem minus_value (a b : Scalar V) (v : Fin V → ℝ) : (minus a b).eval v=a.eval v-b.eval v := rfl
@[simp] theorem times_value (a b : Scalar V) (v : Fin V → ℝ) : (times a b).eval v=a.eval v*b.eval v := rfl
@[simp] theorem negate_value (a : Scalar V) (v : Fin V → ℝ) : (negate a).eval v= -a.eval v := by simp [negate,Expr.eval]

def rotatePoint (k : Frame) (p : PointExpr V) : PointExpr V := match k with
  | .east => p
  | .north => (negate p.2,p.1)
  | .west => (negate p.1,negate p.2)
  | .south => (p.2,negate p.1)

def reflectPoint (p : PointExpr V) : PointExpr V := (negate p.1,p.2)

@[simp] theorem rotate_value (k : Frame) (p : PointExpr V) (v : Fin V → ℝ) :
    pointValue v (rotatePoint k p)=k.apply (pointValue v p) := by cases k <;> simp [pointValue,rotatePoint,Frame.apply]

@[simp] theorem reflect_value (p : PointExpr V) (v : Fin V → ℝ) :
    pointValue v (reflectPoint p)=IntervalTree.reflectSlope (pointValue v p) := by simp [reflectPoint,pointValue,IntervalTree.reflectSlope]

def pointEq (p q : PointExpr V) : Decision V Bool := do
  if ← Decision.compare .equal p.1 q.1 then Decision.compare .equal p.2 q.2 else return false

@[simp] theorem pointEq_value (p q : PointExpr V) (v : Fin V → ℝ) :
    (pointEq p q).eval v=decide (pointValue v p=pointValue v q) := by
  by_cases x : p.1.eval v=q.1.eval v <;> simp [pointEq,Relation.test,x,pointValue,Prod.ext_iff]

def leftTurn (p q r : PointExpr V) : Decision V Bool :=
  Decision.compare .less (times (minus q.2 p.2) (minus r.1 p.1)) (times (minus q.1 p.1) (minus r.2 p.2))

@[simp] theorem leftTurn_value (p q r : PointExpr V) (v : Fin V → ℝ) :
    (leftTurn p q r).eval v=decide (0 < turn (pointValue v p) (pointValue v q) (pointValue v r)) := by
  simp [leftTurn,Relation.test,turn,pointValue,sub_pos]
  rfl

end DCH.Primal.Physical.Workspace
