module

public import DCH.Perturb.Faces
import Mathlib.Tactic

/-! Exact feasibility of a raised query and reconstruction at finite endpoints.
Parallel lines impose a scalar constraint. On either side of that column every
constraint is an explicit bound on the unknown slope. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Filter Set Envelope
open scoped Topology

/-- All incompatible pairs and all failed parallel constraints are tests on
one or two input records. Endpoints may be absent on either side. -/
theorem feasible_iff {S : Finset Point} {q : Point} :
    (activity S q).Nonempty ↔
      (∀ p ∈ S, p.1 = q.1 → p.2 ≤ q.2) ∧
      (∀ p ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 → edgeSlope q r ≤ edgeSlope p q) := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨?_,fun p hp r hr hx hy =>
      ((dual_le_right hy t).mp (ht r hr)).trans ((dual_le_left hx t).mp (ht p hp))⟩
    intro p hp he
    have h := ht p hp
    dsimp [dual] at h
    rw [he] at h
    linarith
  · rintro ⟨par,cross⟩
    let L := S.filter (fun p => p.1 < q.1)
    let R := S.filter (fun p => q.1 < p.1)
    have cut : ∃ t : ℝ, (∀ a ∈ R, edgeSlope q a ≤ t) ∧ (∀ b ∈ L, t ≤ edgeSlope b q) := by
      rcases R.eq_empty_or_nonempty with he | hn
      · rcases L.eq_empty_or_nonempty with hL | hL
        · simp [he,hL]
        · exact ⟨L.inf' hL (fun a => edgeSlope a q), by simp [he],fun a ha => Finset.inf'_le _ ha⟩
      · refine ⟨R.sup' hn (edgeSlope q),fun a ha => Finset.le_sup' _ ha,fun b hb => ?_⟩
        exact Finset.sup'_le _ _ (fun a ha => cross b (Finset.mem_filter.mp hb).1
          a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
    obtain ⟨t,hR,hL⟩ := cut
    refine ⟨t,fun p hp => ?_⟩
    rcases lt_trichotomy p.1 q.1 with hl | he | hr
    · exact (dual_le_left hl _).mpr (hL p (Finset.mem_filter.mpr ⟨hp,hl⟩))
    · dsimp [dual]; rw [he]; linarith [par p hp he]
    · exact (dual_le_right hr _).mpr (hR p (Finset.mem_filter.mpr ⟨hp,hr⟩))

theorem lift_height_tendsto {e : Point → ℝ → ℝ} {p : Point}
    (he : Tendsto (e p) PositiveLimit (𝓝 0)) : Tendsto (fun η => (lift e η p).2) PositiveLimit (𝓝 p.2) := by
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [lift] using tendsto_const_nhds (x := p.2) |>.add
    ((hη.pow 2).mul (tendsto_const_nhds (x := p.1^2) |>.add he))

theorem raise_height_tendsto (q : Point) :
    Tendsto (fun η => (raise q η).2) PositiveLimit (𝓝 q.2) := by
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [raise] using tendsto_const_nhds (x := q.2) |>.add hη

theorem lower_ratio_tendsto {e : Point → ℝ → ℝ} {p : Point} (q : Point)
    (he : Tendsto (e p) PositiveLimit (𝓝 0)) :
    Tendsto (fun η => edgeSlope (raise q η) (lift e η p)) PositiveLimit (𝓝 (edgeSlope q p)) :=
  ((lift_height_tendsto he).sub (raise_height_tendsto q)).div_const _

theorem upper_ratio_tendsto {e : Point → ℝ → ℝ} {p : Point} (q : Point)
    (he : Tendsto (e p) PositiveLimit (𝓝 0)) :
    Tendsto (fun η => edgeSlope (lift e η p) (raise q η)) PositiveLimit (𝓝 (edgeSlope p q)) :=
  ((raise_height_tendsto q).sub (lift_height_tendsto he)).div_const _

theorem feasible_perturbed (S : Finset Point) (q : Point) (e : Point → ℝ → ℝ)
    (he : ∀ p ∈ S, Tendsto (e p) PositiveLimit (𝓝 0)) :
    ∀ᶠ η in PositiveLimit, (activity (S.image (lift e η)) (raise q η)).Nonempty ↔
      (activity S q).Nonempty := by
  by_cases h : (activity S q).Nonempty
  · filter_upwards [activity_relaxed S q e he] with η hs using iff_of_true (h.mono hs) h
  · rw [feasible_iff,not_and_or] at h
    rcases h with h | h
    · push Not at h
      obtain ⟨p,hp,hx,hy⟩ := h
      filter_upwards [(raise_height_tendsto q).eventually_lt (lift_height_tendsto (he p hp)) hy] with η hlt
      rw [feasible_iff,feasible_iff]
      apply iff_of_false
      · intro h; exact (h.1 _ (Finset.mem_image_of_mem _ hp) hx).not_gt hlt
      · intro h; exact (h.1 _ hp hx).not_gt hy
    · push Not at h
      obtain ⟨p,hp,r,hr,hx,hy,hgap⟩ := h
      filter_upwards [(upper_ratio_tendsto q (he p hp)).eventually_lt
        (lower_ratio_tendsto q (he r hr)) hgap] with η hlt
      rw [feasible_iff,feasible_iff]
      apply iff_of_false
      · intro h; exact (h.2 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hr) hx hy).not_gt hlt
      · intro h; exact (h.2 _ hp _ hr hx hy).not_gt hgap

/-- A finite minimum of converging bound functions converges to the original
endpoint. Every winning index for sufficiently small η attains that original
endpoint, including when several records define the same slope. -/
theorem finite_min_stable {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (f : ι → ℝ → ℝ)
    (g : ι → ℝ) (h : ∀ i ∈ I, Tendsto (f i) PositiveLimit (𝓝 (g i))) :
    Tendsto (fun η => I.inf' hI (fun i => f i η)) PositiveLimit (𝓝 (I.inf' hI g)) ∧
    ∀ᶠ η in PositiveLimit, ∀ i ∈ I, f i η = I.inf' hI (fun j => f j η) → g i = I.inf' hI g := by
  refine ⟨Filter.Tendsto.finset_inf'_nhds_apply hI h,(eventually_all_finset I).mpr fun i hi => ?_⟩
  by_cases he : g i = I.inf' hI g
  · simp [he]
  obtain ⟨j,hj,hm⟩ := I.exists_min_image g hI
  have hj' : g j = I.inf' hI g := le_antisymm (Finset.le_inf' _ _ hm) (Finset.inf'_le _ hj)
  have hg : g j < g i := hj'.trans_lt (lt_of_le_of_ne (Finset.inf'_le _ hi) (Ne.symm he))
  filter_upwards [(h j hj).eventually_lt (h i hi) hg] with η hh hwin
  exact (hh.not_ge (hwin ▸ Finset.inf'_le (fun k => f k η) hj)).elim

end DCH.Perturb
