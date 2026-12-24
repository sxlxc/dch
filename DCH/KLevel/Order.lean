module

public import DCH.IntervalTree.Query

/-! Order on either side of a crossing in a nonvertical line arrangement.
Distinct parallel lines retain their intercept order throughout the sweep. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

open Parametric

/-- Absence of a left endpoint denotes the unbounded initial ray. -/
def RightOrder : Option ℝ → Point → Point → Prop
  | none, a, b => b.1 < a.1 ∨ b.1 = a.1 ∧ b.2 < a.2
  | some t, a, b => dual a t < dual b t ∨ dual a t = dual b t ∧ a.1 < b.1

def Past : Option ℝ → ℝ → Prop
  | none, _ => True
  | some s, t => s < t

def ClosedPast : Option ℝ → ℝ → Prop
  | none, _ => True
  | some s, t => s ≤ t

/-- Upper endpoint of the times at which a lies below b. -/
def endTime (a b : Point) : WithTop ℝ := lineBound b a

theorem left_lt_end {l : Option ℝ} {a b : Point} (h : RightOrder l a b)
    {t : ℝ} (ht : endTime a b = t) : Past l t := by
  unfold endTime lineBound at ht
  split at ht
  next hba =>
    have he := WithTop.coe_inj.mp ht
    subst t
    cases l with
    | none => trivial
    | some s =>
      rcases h with h | ⟨_,hs⟩
      · exact (dual_lt_left hba s).mp h
      · exact False.elim (hba.asymm hs)
  next hba => exact False.elim (WithTop.top_ne_coe ht)

theorem ordered_until {l : Option ℝ} {a b : Point} (h : RightOrder l a b)
    (t : ℝ) (hp : ClosedPast l t) (he : ↑t ≤ endTime a b) : dual a t ≤ dual b t := by
  by_cases hs : b.1 < a.1
  · exact (dual_le_left hs t).mpr (WithTop.coe_le_coe.mp (by simpa [endTime,lineBound,hs] using he))
  cases l with
  | none =>
    rcases h with h|⟨h,hb⟩
    · contradiction
    · dsimp [dual]; rw [h]; linarith
  | some s =>
    have hh : dual a s ≤ dual b s := h.elim le_of_lt (fun e => e.1.le)
    change s ≤ t at hp
    unfold dual at *
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hs)) (sub_nonneg.mpr hp)]

theorem strict_until {l : Option ℝ} {a b : Point} (h : RightOrder l a b)
    (t : ℝ) (hp : Past l t) (he : ↑t < endTime a b) : dual a t < dual b t := by
  by_cases hs : b.1 < a.1
  · exact (dual_lt_left hs t).mpr (WithTop.coe_lt_coe.mp (by simpa [endTime,lineBound,hs] using he))
  cases l with
  | none =>
    rcases h with h|⟨h,hb⟩
    · contradiction
    · dsimp [dual]; rw [h]; linarith
  | some s =>
    change s < t at hp
    rcases h with h|⟨h,h'⟩ <;> unfold dual at *
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hs)) (sub_nonneg.mpr hp.le)]
    · nlinarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr hp)]

theorem hit_order {a b : Point} {t : ℝ} (h : endTime a b = ↑t) :
    b.1 < a.1 ∧ dual a t = dual b t ∧ RightOrder (some t) b a := by
  unfold endTime lineBound at h
  split at h
  next hs =>
    obtain rfl : edgeSlope b a = t := WithTop.coe_inj.mp h
    exact ⟨hs,(dual_eq_slope hs).symm,Or.inr ⟨dual_eq_slope hs,hs⟩⟩
  next => exact False.elim (WithTop.top_ne_coe h)

theorem Past.closed {l : Option ℝ} {t : ℝ} (h : Past l t) : ClosedPast l t := by
  cases l with
  | none => trivial
  | some s => exact (show s<t from h).le

/-- Strict order immediately right of a given event implies separation
of the two distinct records. -/
theorem RightOrder.ne {l : Option ℝ} {a b : Point} (h : RightOrder l a b) : a ≠ b := by
  rintro rfl
  cases l <;> simp [RightOrder] at h

end DCH.KLevel
