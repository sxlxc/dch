module

public import DCH.Queries.Machine.SampledClassifier
import Mathlib.Tactic

/-! A fixed query controller for tangent and neighboring-point queries.
The two opposite, tie-resolved cardinal searches distinguish an isolated
query point without a cardinality oracle. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace.Sampling
open PointerMachine IntervalTree Envelope Set

theorem opposite_singleton {S : Finset Point} {q a b : Point}
    (lo : DirectionalAnswer (chartSet S .east false) 0 (some a))
    (hi : DirectionalAnswer (chartSet S .west false) 0 (some b)) :
    (a=q ∧ b=Frame.west.apply q) ↔ S={q} := by
  constructor
  · rintro ⟨rfl,rfl⟩
    refine Finset.ext (fun p => ?_)
    have stored : a∈S := by simpa [chartSet,Frame.apply] using lo.1
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      have ea : Frame.east.apply p ∈ chartSet S .east false := by simpa [chartSet] using Finset.mem_image_of_mem Frame.east.apply hp
      have we : Frame.west.apply p ∈ chartSet S .west false := by simpa [chartSet] using Finset.mem_image_of_mem Frame.west.apply hp
      have yp := lo.2.1 _ ea
      have ym := hi.2.1 _ we
      simp [dual,Frame.apply] at yp ym
      have ye : p.2=a.2 := by linarith
      have xp := lo.2.leftmost ea (by simp [dual,Frame.apply,ye])
      have xm := hi.2.leftmost we (by simp [dual,Frame.apply,ye])
      simp [Frame.apply] at xp xm
      exact Prod.ext (by linarith) ye
    · rintro rfl; exact stored
  · rintro rfl
    exact ⟨by simpa [chartSet,Frame.apply] using lo.1,by simpa [chartSet] using hi.1⟩

def same : Decision (count+count) Bool := do
  if ← pointEq (point (probe .east)) (point original) then
    pointEq (point (probe .west)) (rotatePoint .west (point original))
  else return false

theorem same_result (v : Env) : same.eval v=decide (get v (probe .east)=get v original ∧
    get v (probe .west)=Frame.west.apply (get v original)) := by
  by_cases eq : get v (probe .east)=get v original <;> simp [same,eq]

def remaining : Plan count := same.lower (fun yes => if yes then .finish .isolated else collect)

def tangentPlan : Plan count :=
  .query .vertical .east false (.const 0) (.const 1) (index (probe .east)) (.finish .empty)
    (.query .vertical .west false (.const 0) (.const 1) (index (probe .west)) (.finish .empty) remaining)

private theorem cast_probe {S : Finset Point} {k : Frame} {p} {v : Env}
    (h : Search.valid k false S ((Expr.const 0).eval v) ((Expr.const 1).eval v) p .vertical) :
    DirectionalAnswer (chartSet S k false) 0 p := by simpa [Search.valid,Expr.eval] using h

theorem tangentPlan_result {S : Finset Point} (v : Env) {ans} (run : Plan.Evaluation S tangentPlan v ans) :
    ValidAnswer S (.tangent (get v original)) ans ∧ (S=∅ → ans=.empty) := by
  cases run with
  | miss no go =>
    cases go
    have en : chartSet S .east false=∅ := no
    have es : S=∅ := by simpa [chartSet] using en
    exact ⟨es,fun _ => rfl⟩
  | hit lo go =>
    rename_i a
    have ha := cast_probe lo
    have hn : S.Nonempty := by
      have : (chartSet S .east false).Nonempty := ⟨a,ha.1⟩
      simpa [chartSet] using this
    cases go with
    | miss no _ =>
      have en : chartSet S .west false=∅ := no
      exact (hn.ne_empty (by simpa [chartSet] using en)).elim
    | hit hi go =>
      rename_i b
      have hb := cast_probe hi
      let m := setPair v (index (probe .east)) a
      let w := setPair m (index (probe .west)) b
      have orig : get w original=get v original :=
        (get_other m (by decide : original ≠ probe .west) b).trans (get_other v (by decide : original ≠ probe .east) a)
      have ae : get w (probe .east)=a :=
        (get_other m (by decide : probe .east ≠ probe .west) b).trans (get_self ..)
      have be : get w (probe .west)=b := get_self ..
      have one := opposite_singleton (q:=get v original) ha hb
      have result : same.eval w=decide (S={get v original}) := by rw [same_result,ae,be,orig]; exact decide_eq_decide.mpr one
      have last := Decision.lower_result same (fun yes => if yes then Plan.finish .isolated else collect) go
      change Plan.Evaluation S (if same.eval w then _ else _) w ans at last
      refine ⟨?_,fun h => (hn.ne_empty h).elim⟩
      by_cases z : S={get v original}
      · simp [result,z] at last
        cases last
        simp [Reply.value,ValidAnswer,IncidentNeighbors,z]
      · simp [result,z] at last
        have en : (S.erase (get v original)).Nonempty := by
          by_contra! empty
          have sub : S⊆{get v original} := by
            intro p hp
            by_contra neq
            simpa [empty] using Finset.mem_erase.mpr ⟨(by simpa using neq : p≠get v original),hp⟩
          exact (Finset.subset_singleton_iff.mp sub).elim hn.ne_empty z
        rw [←orig] at en ⊢
        exact collect_result w en last

end DCH.Primal.Physical.Workspace.Sampling
