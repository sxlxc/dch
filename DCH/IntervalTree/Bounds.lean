module

public import DCH.Geometry.Tangents
import Mathlib.Tactic

/-! Slope-directed bounds for the path query of §3.7. The smallest upper
bound is meaningful even when the query line misses the lower envelope.
The top element denotes absence of any line of strictly smaller slope. -/

@[expose] public section

noncomputable section

namespace DCH.Parametric
open Envelope

def lineBound (a q : Point) : WithTop ℝ :=
  if a.1 < q.1 then ↑(edgeSlope a q) else ⊤

def rightBound (S : Finset Point) (q : Point) : WithTop ℝ :=
  S.inf (fun a => lineBound a q)

@[simp] theorem rightBound_union (S T : Finset Point) (q : Point) :
    rightBound (S ∪ T) q = min (rightBound S q) (rightBound T q) := Finset.inf_union

theorem rightBound_anti {S T : Finset Point} (h : T ⊆ S) (q : Point) :
    rightBound S q ≤ rightBound T q :=
  Finset.le_inf fun _ ha => Finset.inf_le (h ha)

theorem le_rightBound {S : Finset Point} {q : Point} {t : ℝ} :
    ↑t ≤ rightBound S q ↔ ∀ a ∈ S, a.1 < q.1 → dual q t ≤ dual a t := by
  simp only [rightBound, Finset.le_inf_iff]
  constructor
  · intro h a ha hlt
    exact (dual_le_left hlt t).mpr (WithTop.coe_le_coe.mp (by simpa [lineBound,hlt] using h a ha))
  · intro h a ha
    by_cases hlt : a.1 < q.1
    · simpa [lineBound,hlt] using (dual_le_left hlt t).mp (h a ha hlt)
    · simp [lineBound,hlt]

theorem le_bound_of_active {S : Finset Point} {q : Point} {t : ℝ} (h : t ∈ activity S q) :
    ↑t ≤ rightBound S q := le_rightBound.mpr fun a ha _ => h a ha

/-- To the right of an already feasible time, the decreasing constraints are
the only ones that can fail. This includes the missing-bound case. -/
theorem active_after {S : Finset Point} {q : Point} {s t : ℝ}
    (hs : s ∈ activity S q) (hst : s ≤ t) :
    t ∈ activity S q ↔ ↑t ≤ rightBound S q := by
  refine ⟨le_bound_of_active, fun hb a ha => ?_⟩
  by_cases h : a.1 < q.1
  · exact le_rightBound.mp hb a ha h
  have h₀ := hs a ha
  unfold dual at *
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr hst)]

/-- For feasible global queries, the finite slope-directed bound is exactly
the greatest feasible time. -/
theorem rightBound_eq_iff {S : Finset Point} {q : Point} {t : ℝ}
    (hne : (activity S q).Nonempty) : rightBound S q = ↑t ↔ IsGreatest (activity S q) t := by
  obtain ⟨x,hx⟩ := hne
  constructor
  · intro h
    have hxt : x ≤ t := WithTop.coe_le_coe.mp (h ▸ le_bound_of_active hx)
    exact ⟨(active_after hx hxt).mpr h.ge,
      fun y hy => WithTop.coe_le_coe.mp (h ▸ le_bound_of_active hy)⟩
  · intro ht
    have hb := le_bound_of_active ht.1
    rcases WithTop.ne_top_iff_exists.mp (show rightBound S q ≠ ⊤ by
      intro h
      have := (active_after ht.1 (show t ≤ t+1 by linarith)).mpr (by simp [h])
      linarith [ht.2 this]) with ⟨b, hb'⟩
    rw [← hb'] at hb ⊢
    exact congrArg _ (le_antisymm (ht.2 ((active_after ht.1 (WithTop.coe_le_coe.mp hb)).mpr hb'.le))
      (WithTop.coe_le_coe.mp hb))

/-- A separator on the current path gives the same branch decision for the
partial candidate as for the true contact. This comparison includes equality
and unbounded partial candidates, without a general-position hypothesis. -/
theorem separator_comparison {S T : Finset Point} (hTS : T ⊆ S) {q : Point} {c : ℝ}
    (feasible : (activity S q).Nonempty)
    (agree : c ∈ activity T q → c ∈ activity S q) :
    ↑c ≤ rightBound T q ↔ ↑c ≤ rightBound S q := by
  refine ⟨fun h => ?_, fun h => h.trans (rightBound_anti hTS q)⟩
  obtain ⟨x,hx⟩ := feasible
  rcases le_total c x with hcx | hxc
  · exact (WithTop.coe_le_coe.mpr hcx).trans (le_bound_of_active hx)
  · exact le_bound_of_active (agree ((active_after (activity_antitone hTS q hx) hxc).mpr h))

end DCH.Parametric
