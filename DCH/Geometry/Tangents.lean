module

public import DCH.Geometry.Chain
public import DCH.Envelope
import Mathlib.Tactic

/-! # Upper tangent slopes, including ties at the contact face -/

@[expose] public section

namespace DCH

open Set Envelope

theorem dual_le_right {p q : Point} (h : p.1 < q.1) (t : ℝ) :
    dual p t ≤ dual q t ↔ edgeSlope p q ≤ t := by
  unfold dual edgeSlope
  rw [div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h' <;> linarith

theorem dual_le_left {p q : Point} (h : q.1 < p.1) (t : ℝ) :
    dual p t ≤ dual q t ↔ t ≤ edgeSlope q p := by
  unfold dual edgeSlope
  rw [le_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h' <;> linarith

theorem dual_eq_slope {p q : Point} (h : p.1 < q.1) :
    dual p (edgeSlope p q) = dual q (edgeSlope p q) := by
  unfold dual edgeSlope
  field_simp [(sub_pos.mpr h).ne']
  ring

theorem dual_lt_right {p q : Point} (h : p.1 < q.1) (t : ℝ) :
    dual p t < dual q t ↔ edgeSlope p q < t := by
  exact (not_le.symm.trans (not_congr (dual_le_left h t))).trans not_le

theorem dual_lt_left {p q : Point} (h : q.1 < p.1) (t : ℝ) :
    dual p t < dual q t ↔ t < edgeSlope q p := by
  exact (not_le.symm.trans (not_congr (dual_le_right h t))).trans not_le

theorem lt_envelope_iff {S : Finset Point} {hS : S.Nonempty} {c t : ℝ} :
    c < envelope S hS t ↔ ∀ p ∈ S, c < dual p t := by
  refine ⟨fun h p hp => h.trans_le (envelope_le hp t), ?_⟩
  intro h
  obtain ⟨p, hp, he⟩ := envelope_attained S hS t
  exact (h p hp).trans_eq he

private theorem same_column_below {S : Set Point} {p q : Point}
    (hp : p ∉ upperClosure S) (hq : q ∈ S) (hx : q.1 = p.1) (t : ℝ) :
    dual p t < dual q t := by
  have h : q.2 < p.2 := by
    apply lt_of_not_ge
    intro hle
    exact hp ⟨q.2, hle, by rw [← hx]; exact subset_convexHull ℝ _ hq⟩
  unfold dual
  rw [hx]
  linarith

/-- Two-crossing case of paper Lemma 3. The smaller dual time is the
contact to the right of the query, the larger one the contact to its left.
The strict inequality holds exactly between the two crossings. -/
theorem tangent_crossings {S : Finset Point} {p : Point} (hp : p ∉ upperClosure S)
    (hLeft : ∃ l ∈ S, l.1 < p.1) (hRight : ∃ r ∈ S, p.1 < r.1) :
    ∃ l ∈ S, ∃ r ∈ S, l.1 < p.1 ∧ p.1 < r.1 ∧
      edgeSlope p r < edgeSlope l p ∧
      activity S p = Icc (edgeSlope p r) (edgeSlope l p) ∧
      (∀ t, dual p t < envelope S (hLeft.imp (fun _ h => h.1)) t ↔
        t ∈ Ioo (edgeSlope p r) (edgeSlope l p)) := by
  classical
  let L := S.filter fun q => q.1 < p.1
  let R := S.filter fun q => p.1 < q.1
  obtain ⟨l, hl, hmin⟩ := L.exists_min_image (fun q => edgeSlope q p)
    (Finset.filter_nonempty_iff.mpr hLeft)
  obtain ⟨r, hr, hmax⟩ := R.exists_max_image (edgeSlope p)
    (Finset.filter_nonempty_iff.mpr hRight)
  obtain ⟨hlS,hlx⟩ := Finset.mem_filter.mp hl
  obtain ⟨hrS,hrx⟩ := Finset.mem_filter.mp hr
  refine ⟨l, hlS, r, hrS, hlx, hrx, slopes_of_above hp hlS hrS hlx hrx, ?_, ?_⟩
  · ext t
    constructor
    · intro h
      exact ⟨(dual_le_right hrx _).mp (h r hrS), (dual_le_left hlx _).mp (h l hlS)⟩
    · intro h q hq
      rcases lt_trichotomy q.1 p.1 with h₁ | h₂ | h₃
      · exact (dual_le_left h₁ _).mpr (h.2.trans (hmin q (Finset.mem_filter.mpr ⟨hq,h₁⟩)))
      · exact (same_column_below hp hq h₂ _).le
      · exact (dual_le_right h₃ _).mpr ((hmax q (Finset.mem_filter.mpr ⟨hq,h₃⟩)).trans h.1)
  · intro t
    apply lt_envelope_iff.trans
    constructor
    · intro h
      exact ⟨(dual_lt_right hrx _).mp (h r hrS), (dual_lt_left hlx _).mp (h l hlS)⟩
    · intro h q hq
      rcases lt_trichotomy q.1 p.1 with h₁ | h₂ | h₃
      · exact (dual_lt_left h₁ _).mpr (h.2.trans_le (hmin q (Finset.mem_filter.mpr ⟨hq,h₁⟩)))
      · exact same_column_below hp hq h₂ _
      · exact (dual_lt_right h₃ _).mpr ((hmax q (Finset.mem_filter.mpr ⟨hq,h₃⟩)).trans_lt h.1)

/-- A query left of the entire span has one finite upper tangent, with
strictly smaller query ordinate at every later dual time. -/
theorem tangent_left_of_span {S : Finset Point} (hS : S.Nonempty) {p : Point}
    (hx : ∀ q ∈ S, p.1 < q.1) :
    ∃ r ∈ S, activity S p = Ici (edgeSlope p r) ∧
      ∀ t, dual p t < envelope S hS t ↔ edgeSlope p r < t := by
  obtain ⟨r,hr,hmax⟩ := S.exists_max_image (edgeSlope p) hS
  refine ⟨r, hr, ?_, ?_⟩
  · ext t
    exact ⟨fun h => (dual_le_right (hx _ hr) _).mp (h r hr), fun h q hq =>
      (dual_le_right (hx _ hq) _).mpr ((hmax _ hq).trans h)⟩
  · intro t
    exact lt_envelope_iff.trans ⟨fun h => (dual_lt_right (hx _ hr) _).mp (h r hr),
      fun h q hq => (dual_lt_right (hx _ hq) _).mpr ((hmax _ hq).trans_lt h)⟩

/-- A query right of the entire span has one finite upper tangent, with
strictly smaller query ordinate at every earlier dual time. -/
theorem tangent_right_of_span {S : Finset Point} (hS : S.Nonempty) {p : Point}
    (hx : ∀ q ∈ S, q.1 < p.1) :
    ∃ l ∈ S, activity S p = Iic (edgeSlope l p) ∧
      ∀ t, dual p t < envelope S hS t ↔ t < edgeSlope l p := by
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image (fun q => edgeSlope q p) hS
  refine ⟨l, hl, ?_, ?_⟩
  · ext t
    exact ⟨fun h => (dual_le_left (hx _ hl) _).mp (h l hl), fun h q hq =>
      (dual_le_left (hx _ hq) _).mpr (h.trans (hmin _ hq))⟩
  · intro t
    exact lt_envelope_iff.trans ⟨fun h => (dual_lt_left (hx _ hl) _).mp (h l hl),
      fun h q hq => (dual_lt_left (hx _ hq) _).mpr (h.trans_le (hmin _ hq))⟩

end DCH
