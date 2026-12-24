module

public import DCH.Perturb
public import DCH.Geometry.Tangents
import Mathlib.Tactic

/-! Recovery of maximal upper faces and tied tangent endpoints after a convex
lift. All winning indices are interpreted at the original coordinates. -/

@[expose] public section
noncomputable section

namespace DCH.Perturb
open Filter Set Envelope
open scoped Topology

/-- At a fixed slope the first-order horizontal probe breaks ties in the
unperturbed minimum by the chosen extreme slope of the active lines. -/
theorem recoverUpperFaces (S : Finset Point) (q : Point) (hq : q ∈ S) (t : ℝ)
    (e : Point → ℝ → ℝ) (he : ∀ p ∈ S, Tendsto (e p) PositiveLimit (𝓝 0))
    (s : ℝ) (hs : s ≠ 0) (active : t ∈ activity S q)
    (endpoint : ∀ p ∈ S, t ∈ activity S p → s*q.1 ≤ s*p.1) :
    ∀ᶠ η in PositiveLimit, ∀ p ∈ S, p ≠ q →
      dual (lift e η q) (t+s*η) < dual (lift e η p) (t+s*η) := by
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ η in PositiveLimit, 0 < η := eventually_mem_nhdsWithin
  apply (eventually_all_finset S).mpr
  intro p hp
  by_cases hn : p = q
  · simp [hn]
  have Δ := (tendsto_const_nhds (x := q.1^2) |>.add (he q hq)).sub
    (tendsto_const_nhds (x := p.1^2) |>.add (he p hp))
  let v := s*(p.1-q.1)
  let f := fun η : ℝ => v + η * ((q.1^2+e q η) - (p.1^2+e p η))
  have hf : Tendsto f PositiveLimit (𝓝 v) := by simpa [f] using tendsto_const_nhds (x := v) |>.add (hη.mul Δ)
  let gap := dual p t - dual q t
  have formula (η : ℝ) :
      dual (lift e η p) (t+s*η) - dual (lift e η q) (t+s*η) = gap + η * f η := by
    dsimp [dual,lift,gap,f,v]
    ring
  rcases lt_or_eq_of_le (active p hp) with hlt | hEq
  · have hg : Tendsto (fun η => gap + η*f η) PositiveLimit (𝓝 gap) := by
      simpa using tendsto_const_nhds (x := gap) |>.add (hη.mul hf)
    have hgap : 0 < gap := sub_pos.mpr hlt
    filter_upwards [hg.eventually_const_lt hgap] with η h _
    exact sub_pos.mp ((formula η).trans_gt h)
  · have hpactive : t ∈ activity S p := fun a ha => hEq ▸ active a ha
    have vx := endpoint p hp hpactive
    have hdiff : q.1 ≠ p.1 := by
      intro hx
      apply hn
      have h := hEq
      unfold dual at h
      rw [hx] at h
      exact Prod.ext hx.symm (by linarith)
    have hv : 0 < v := by
      dsimp [v]
      exact lt_of_le_of_ne (by linarith) (Ne.symm (mul_ne_zero hs (sub_ne_zero.mpr hdiff.symm)))
    filter_upwards [hf.eventually_const_lt hv,hpos] with η hf' hη' _
    apply sub_pos.mp
    rw [formula]
    have hz : gap = 0 := sub_eq_zero.mpr hEq.symm
    simpa [hz] using mul_pos hη' hf'

/-- A positive slack of order η dominates the η² perturbations, so every
feasible support slope remains feasible after raising the query. -/
def raise (q : Point) (η : ℝ) : Point := (q.1,q.2+η)

theorem activity_relaxed (S : Finset Point) (q : Point) (e : Point → ℝ → ℝ)
    (he : ∀ p ∈ S, Tendsto (e p) PositiveLimit (𝓝 0)) :
    ∀ᶠ η in PositiveLimit, activity S q ⊆ activity (S.image (lift e η)) (raise q η) := by
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrelax : ∀ᶠ η in PositiveLimit, ∀ p ∈ S, η * (p.1^2 + e p η) ≤ 1 := by
    refine (eventually_all_finset S).mpr fun p hp => ?_
    have h : Tendsto (fun η => η*(p.1^2+e p η)) PositiveLimit (𝓝 0) := by
      simpa using hη.mul (tendsto_const_nhds (x := p.1^2) |>.add (he p hp))
    exact (h.eventually_lt_const zero_lt_one).mono fun _ h' => h'.le
  filter_upwards [hrelax, (eventually_mem_nhdsWithin : ∀ᶠ η in PositiveLimit, 0 < η)]
    with η h hηpos t ht p hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  have old := ht a ha
  dsimp [dual,lift,raise] at old ⊢
  nlinarith [mul_le_mul_of_nonneg_left (h a ha) (le_of_lt hηpos)]

end DCH.Perturb
