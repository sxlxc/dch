module
public import DCH.Unified.Merger.DisjointCore.ShadowExec
public import DCH.Unified.Merger.DisjointCore.Archive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open scoped Classical

open PerturbCmp Shadow Filter
open DCH.Perturb (HasSign)

theorem accepts_sign {o : Ordering} {x : ℝ} (h : HasSign o x) (high : Bool) :
    accepts high o = true ↔ if high then x ≤ 0 else 0 ≤ x := by
  cases o <;> cases high <;> simp [HasSign,accepts] at h ⊢ <;> linarith

theorem accepts_scaled {o : Ordering} {x w : ℝ} (h : HasSign o (x*w^2))
    (hw : w ≠ 0) (high : Bool) :
    accepts high o = true ↔ if high then x ≤ 0 else 0 ≤ x := by
  rw [accepts_sign h]
  have pos := sq_pos_of_ne_zero hw
  cases high <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro e <;> nlinarith

def Across (high : Bool) (v z : Point) := if high then z.1 ≤ v.1 else v.1 ≤ z.1
def Directed (high : Bool) (v n : Point) := if high then n.1 < v.1 else v.1 < n.1

theorem orient_line (high : Bool) (v n z : Point) (dir : Directed high v n) :
    0 ≤ (if high then orientReal n v z else orientReal v n z) ↔
      lineYAt v n z.1 ≤ z.2 := by
  unfold lineYAt
  rw [← le_sub_iff_add_le']
  cases high <;> simp only [Directed,Bool.false_eq_true,↓reduceIte,orientReal] at dir ⊢
  · rw [div_le_iff₀ (sub_pos.mpr dir)]
    constructor <;> intro h <;> linarith
  rw [div_le_iff_of_neg (sub_neg.mpr dir)]
  constructor <;> intro h <;> linarith

theorem column_correct (high : Bool) (v : Loc) (l : Line) (q : Loc) (hit : q ∈ l.hitA) :
    ∀ᶠ t in levels, ∀ z, l.exitAt t z →
      (column high v.point l.a.point l.b.point q.point (l.hitB.map Loc.point) = true ↔
        Across high (v.eval t) z) := by
  cases e : l.hitB with
  | none =>
    filter_upwards [decidePred_sound polyCmpX ![q.point,v.point]] with t h
    intro z hz
    obtain ⟨d,m,hz⟩ := hz
    obtain rfl : q = d := Option.some.inj ((show l.hitA = some q from hit).symm.trans m)
    rw [e] at hz
    rw [eval_polyCmpX] at h
    rw [Option.map_none,column,accepts_sign h]
    change (if high then (q.eval t).1 - (v.eval t).1 ≤ 0 else 0 ≤ (q.eval t).1 - (v.eval t).1) ↔ _
    simp [Across,hz.1,sub_nonneg]
  | some r =>
    filter_upwards [decidePred_sound polyMeetXVsPt ![l.a.point,l.b.point,q.point,r.point,v.point]]
      with t h
    intro z hz
    obtain ⟨d,m,hz⟩ := hz
    obtain rfl : q = d := Option.some.inj ((show l.hitA = some q from hit).symm.trans m)
    rw [e] at hz
    obtain ⟨hw,rfl⟩ := hz
    rw [eval_polyMeetXVsPt _ hw] at h
    rw [Option.map_some,column,accepts_scaled h hw]
    cases high <;> simp [Across,Loc.eval,sub_nonneg]

end DCH.Unified.Merger.DisjointCoreFront
