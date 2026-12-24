module

public import DCH.Queries.Machine.Sampling
public import DCH.Queries.Machine.Classify
import Mathlib.Tactic

/-! Reject candidate slopes which miss the query, using only multiplication,
subtraction and equality. A zero denominator agrees with total division at
zero in the chart operation. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace.Sampling
open PointerMachine IntervalTree Envelope

def candidate (k : Key) : ContactExpr (count+count) :=
  ⟨k.1,num k,den k,(point (entry k 1),reflectPoint (point (entry k 2)))⟩

theorem candidate_value (k : Key) (v : Env) : (candidate k).value v =
    ⟨k.1,Samples.slope (get v original) k.1 k.2 (read v k).source,
      ⟨(read v k).low,reflectSlope (read v k).high⟩⟩ := by
  simp [ContactExpr.value,candidate,slope_value,faceValue,read]

def onLine (p q : PointExpr V) (a b : Scalar V) : Decision V Bool := do
  if ← Decision.compare .equal b (.const 0) then Decision.compare .equal p.2 q.2
  else Decision.compare .equal (times (minus p.1 q.1) a) (times (minus p.2 q.2) b)

theorem onLine_result (p q : PointExpr V) (a b : Scalar V) (v : Fin V → ℝ) :
    (onLine p q a b).eval v = decide (dual (pointValue v p) (a.eval v/b.eval v)=dual (pointValue v q) (a.eval v/b.eval v)) := by
  by_cases zero : b.eval v=0
  · simp [onLine,Relation.test,Expr.eval,zero,dual,pointValue]
  · simp only [onLine,Decision.eval_bind,Decision.eval_compare,Relation.test,Expr.eval,decide_eq_true_eq,zero,ite_false,
      times_value,minus_value,dual,pointValue]
    apply decide_eq_decide.mpr
    field_simp [zero]
    constructor <;> intro h <;> linarith only [h]

def select (k : Key) : Decision (count+count) (Option (ContactExpr (count+count))) := do
  let hit ← onLine (rotatePoint k.1 (point original)) (point (entry k 1)) (num k) (den k)
  return if hit then some (candidate k) else none

def table (v : Env) : Samples.Table := fun k rev => read v (k,rev)

theorem select_result (k : Key) (v : Env) :
    ((select k).eval v).map (ContactExpr.value v)=Samples.rowCandidate (get v original) k.1 k.2 (read v k) := by
  simp only [select,Decision.eval_bind,Decision.eval_pure,onLine_result,rotate_value,point_value,slope_value,
    decide_eq_true_eq,Samples.rowCandidate,read]
  split <;> simp_all [candidate_value,read]

def classifyRows : Decision (count+count) (Reply (count+count)) := do
  let cs ← Decision.filterMap select Samples.indices
  symbolicClassify cs (point original)

theorem classifyRows_value (v : Env) :
    ((classifyRows.eval v).value v)=classify (Samples.all (get v original) (table v)) (get v original) := by
  have hh := Decision.filterMap_result v select (fun k => Samples.rowCandidate (get v original) k.1 k.2 (read v k))
    (ContactExpr.value v) (fun k => select_result k v) Samples.indices
  simp only [classifyRows,Decision.eval_bind,symbolicClassify_result,point_value,hh]
  rfl

def collect := rows Samples.indices (classifyRows.lower Plan.finish)

theorem collect_result {S : Finset Point} (v : Env) {ans} (hn : (S.erase (get v original)).Nonempty)
    (run : Plan.Evaluation S collect v ans) : ValidAnswer S (.tangent (get v original)) ans := by
  obtain ⟨w,final,all,held⟩ := rows_result (hn.mono (Finset.erase_subset ..)) Samples.indices _ v run
  have qeq : get w original=get v original := held _ (fun _ _ _ => original_ne _ _)
  have valid : ∀ k r, (table w k r).Valid (get w original) k r S := fun k r => all _ (Samples.mem_indices k r)
  have out := Decision.lower_result classifyRows Plan.finish final
  cases out
  rw [classifyRows_value,←qeq]
  exact classify_correct (fun _ => Samples.sound valid) (Samples.complete valid) (qeq ▸ hn)

end DCH.Primal.Physical.Workspace.Sampling
