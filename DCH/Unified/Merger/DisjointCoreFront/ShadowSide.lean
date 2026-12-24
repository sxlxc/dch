module
public import DCH.Unified.Merger.DisjointCoreFront.ShadowGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open Filter PerturbCmp Shadow
open scoped Classical

set_option maxHeartbeats 650000 in
theorem side_correct (high : Bool) (v n : Loc) (l : Line) (q : Loc) (hit : q ∈ l.hitA) :
    ∀ᶠ t in levels, ∀ z, l.exitAt t z → (l.a.eval t).1 < (l.b.eval t).1 →
      Directed high (v.eval t) (n.eval t) →
      (side high v.point n.point l.a.point l.b.point q.point (l.hitB.map Loc.point) = true ↔
        lineYAt (v.eval t) (n.eval t) z.1 ≤ z.2) := by
  cases e : l.hitB with
  | none =>
    filter_upwards [decidePred_sound polyRayShadow ![v.point,n.point,l.a.point,l.b.point,q.point]]
      with t h
    intro z hz ray direction
    obtain ⟨d,m,hz⟩ := hz
    obtain rfl : q = d := Option.some.inj ((show l.hitA = some q from hit).symm.trans m)
    rw [e] at hz
    have hn : (n.eval t).1 - (v.eval t).1 ≠ 0 := by
      cases high <;> simp [Directed] at direction <;> linarith
    have hl := (sub_pos.mpr ray).ne'
    rw [eval_polyRayShadow _ hn hl] at h
    rw [Option.map_none,side,accepts_scaled h (mul_ne_zero hn hl),hz.2,hz.1]
    simp [Loc.eval]
  | some r =>
    let args := if high then ![n.point,v.point,l.a.point,l.b.point,q.point,r.point]
      else ![v.point,n.point,l.a.point,l.b.point,q.point,r.point]
    filter_upwards [decidePred_sound polySideOfMeet args] with t h
    intro z hz _ direction
    obtain ⟨d,m,hz⟩ := hz
    obtain rfl : q = d := Option.some.inj ((show l.hitA = some q from hit).symm.trans m)
    rw [e] at hz
    obtain ⟨hw,rfl⟩ := hz
    rw [← orient_line high _ _ _ direction,Option.map_some,side]
    cases high <;> simp only [args,Bool.false_eq_true,↓reduceIte] at h ⊢ <;>
      rw [eval_polySideOfMeet _ hw] at h <;> exact accepts_scaled h hw false

def shadowAt (high : Bool) (v : Loc) (n : Option Loc) (t : Params) (z : Point) :=
  Across high (v.eval t) z ∨ ∃ w ∈ n, lineYAt (v.eval t) (w.eval t) z.1 ≤ z.2

theorem value_correct (high : Bool) (v : Loc) (n : Option Loc) (l : Line) :
    ∀ᶠ t in levels, ∀ z, l.exitAt t z → (l.a.eval t).1 < (l.b.eval t).1 →
      (∀ w ∈ n, Directed high (v.eval t) (w.eval t)) →
      (value high v n (some l) = true ↔ shadowAt high v n t z) := by
  cases e : l.hitA with
  | none =>
    exact Eventually.of_forall fun t z h => by simp [Line.exitAt,e] at h
  | some q =>
    have hit : q ∈ l.hitA := e
    cases n with
    | none =>
      filter_upwards [column_correct high v l q hit] with t c
      intro z hz _ _
      simpa [value,score,e,shadowAt] using c z hz
    | some w =>
      filter_upwards [column_correct high v l q hit,side_correct high v w l q hit] with t c d
      intro z hz ray dir
      simp [value,score,e,shadowAt,c z hz,d z hz ray (dir w rfl)]

end DCH.Unified.Merger.DisjointCoreFront
