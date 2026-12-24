module

public import DCH.Geometry.Chain
import Mathlib.Tactic

/-! Convex vertical perturbation of §10. The error is written as η² times
a function tending to zero. All eventual statements use positive η. -/

@[expose] public section

noncomputable section

namespace DCH.Perturb

open Filter Set
open scoped Topology

abbrev PositiveLimit := 𝓝[>] (0 : ℝ)

def lift (error : Point → ℝ → ℝ) (η : ℝ) (p : Point) : Point :=
  (p.1, p.2 + η^2 * (p.1^2 + error p η))

/-- Positive exactly when the middle point is strictly above the chord joining
the outer points at strictly increasing abscissas. -/
def margin (l p r : Point) : ℝ :=
  (p.2-l.2)*(r.1-p.1) - (r.2-p.2)*(p.1-l.1)

theorem slope_iff_margin {l p r : Point} (hl : l.1 < p.1) (hr : p.1 < r.1) :
    edgeSlope p r < edgeSlope l p ↔ 0 < margin l p r := by
  unfold edgeSlope margin
  rw [div_lt_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hl)]
  constructor <;> intro h <;> linarith

private def coefficient (e : Point → ℝ → ℝ) (η : ℝ) (l p r : Point) : ℝ :=
  -(r.1-l.1)*(p.1-l.1)*(r.1-p.1) +
  (e p η - e l η)*(r.1-p.1) - (e r η - e p η)*(p.1-l.1)

private theorem margin_lift (e : Point → ℝ → ℝ) (η : ℝ) (l p r : Point) :
    margin (lift e η l) (lift e η p) (lift e η r) =
      margin l p r + η^2 * coefficient e η l p r := by
  dsimp [margin, coefficient, lift]
  ring

theorem eventually_slope {l p r : Point} {e : Point → ℝ → ℝ}
    (hel : Tendsto (e l) PositiveLimit (𝓝 0)) (hep : Tendsto (e p) PositiveLimit (𝓝 0))
    (her : Tendsto (e r) PositiveLimit (𝓝 0)) (hl : l.1 < p.1) (hr : p.1 < r.1) :
    ∀ᶠ η in PositiveLimit, (edgeSlope (lift e η p) (lift e η r) <
        edgeSlope (lift e η l) (lift e η p) ↔ edgeSlope p r < edgeSlope l p) := by
  let c := -(r.1-l.1)*(p.1-l.1)*(r.1-p.1)
  have hc : c < 0 := by
    dsimp [c]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr (hl.trans hr)))
      (sub_pos.mpr hl)) (sub_pos.mpr hr)
  have hcoef : Tendsto (fun η => coefficient e η l p r) PositiveLimit (𝓝 c) := by
    simpa [coefficient, c] using
      (tendsto_const_nhds (x := c) |>.add ((hep.sub hel).mul_const (r.1-p.1))
        |>.sub ((her.sub hep).mul_const (p.1-l.1)))
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun η => margin l p r + η^2 * coefficient e η l p r)
      PositiveLimit (𝓝 (margin l p r)) := by
    simpa using tendsto_const_nhds (x := margin l p r) |>.add ((hη.pow 2).mul hcoef)
  have hpos : ∀ᶠ η in PositiveLimit, 0 < η := eventually_mem_nhdsWithin
  by_cases hm : 0 < margin l p r
  · filter_upwards [hlim.eventually_const_lt hm] with η hηm
    rwa [slope_iff_margin (l := lift e η l) (p := lift e η p) (r := lift e η r) hl hr, margin_lift, slope_iff_margin hl hr,
      iff_true_intro hm, iff_true]
  · filter_upwards [hcoef.eventually_lt_const hc, hpos] with η hηc hηpos
    rw [slope_iff_margin (l := lift e η l) (p := lift e η p) (r := lift e η r) hl hr, margin_lift, slope_iff_margin hl hr,
      iff_false_intro hm, iff_false]
    exact not_lt.mpr ((add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sq_pos_of_pos hηpos) hηc)).le.trans
      (le_of_not_gt hm))

private theorem tendsto_height {p : Point} {e : Point → ℝ → ℝ}
    (he : Tendsto (e p) PositiveLimit (𝓝 0)) :
    Tendsto (fun η => (lift e η p).2) PositiveLimit (𝓝 p.2) := by
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [lift] using tendsto_const_nhds (x := p.2) |>.add
    ((hη.pow 2).mul (tendsto_const_nhds (x := p.1^2) |>.add he))

/-- The perturbation preserves every strict vertex identity simultaneously for every
subset. This version also allows several original points in a vertical column. -/
theorem upperVertices_lift (U : Finset Point) (e : Point → ℝ → ℝ)
    (he : ∀ p ∈ U, Tendsto (e p) PositiveLimit (𝓝 0)) :
    ∀ᶠ η in PositiveLimit, Set.InjOn (lift e η) U ∧
      ∀ S ⊆ U, ∀ p ∈ S, (lift e η p ∈ upperVertices (S.image (lift e η)) ↔
        p ∈ upperVertices S) := by
  classical
  have triples : ∀ᶠ η in PositiveLimit, ∀ l ∈ U, ∀ p ∈ U, ∀ r ∈ U,
      l.1 < p.1 → p.1 < r.1 → (edgeSlope (lift e η p) (lift e η r) <
        edgeSlope (lift e η l) (lift e η p) ↔ edgeSlope p r < edgeSlope l p) := by
    refine (eventually_all_finset U).mpr fun l hl => (eventually_all_finset U).mpr fun p hp =>
      (eventually_all_finset U).mpr fun r hr => ?_
    by_cases hlp : l.1 < p.1 <;> by_cases hpr : p.1 < r.1
    · exact (eventually_slope (he l hl) (he p hp) (he r hr) hlp hpr).mono fun η h _ _ => h
    all_goals simp [*]
  have heights : ∀ᶠ η in PositiveLimit, ∀ p ∈ U, ∀ q ∈ U,
      p.2 < q.2 → (lift e η p).2 < (lift e η q).2 := by
    refine (eventually_all_finset U).mpr fun p hp => (eventually_all_finset U).mpr fun q hq => ?_
    by_cases h : p.2 < q.2
    · exact ((tendsto_height (he p hp)).eventually_lt (tendsto_height (he q hq)) h).mono
        fun η hk _ => hk
    · simp [h]
  filter_upwards [triples, heights] with η ht hy
  have inj : Set.InjOn (lift e η) U := by
    intro p hp q hq hpq
    have hx := congrArg Prod.fst hpq
    refine Prod.ext hx ?_
    have eqy := congrArg Prod.snd hpq
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact ((hy p hp q hq h).ne eqy).elim
    · exact h
    · exact ((hy q hq p hp h).ne eqy.symm).elim
  refine ⟨inj, ?_⟩
  intro S hS p hp
  rw [upperVertex_iff_slopes, upperVertex_iff_slopes]
  constructor
  · rintro ⟨_, hcol, hslope⟩
    refine ⟨hp, ?_, ?_⟩
    · intro q hq hqp hne
      have h := hcol _ (Finset.mem_image_of_mem _ hq) hqp (fun h => hne (inj (hS hq) (hS hp) h))
      rcases lt_trichotomy q.2 p.2 with h' | h' | h'
      · exact h'
      · exact (hne (Prod.ext hqp h')).elim
      · exact (h.not_gt (hy p (hS hp) q (hS hq) h')).elim
    · intro l hl r hr hlp hpr
      exact (ht l (hS hl) p (hS hp) r (hS hr) hlp hpr).mp
        (hslope _ (Finset.mem_image_of_mem _ hl) _ (Finset.mem_image_of_mem _ hr) hlp hpr)
  · rintro ⟨_, hcol, hslope⟩
    refine ⟨Finset.mem_image_of_mem _ hp, ?_, ?_⟩
    · intro q hq hqp hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      exact hy u (hS hu) p (hS hp) (hcol u hu hqp (fun h => hne (congrArg _ h)))
    · intro l hl r hr hlp hpr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
      exact (ht a (hS ha) p (hS hp) b (hS hb) hlp hpr).mpr (hslope a ha b hb hlp hpr)

/-- With one choice of perturbation, the ordered chains of every subset are
obtained by lifting the old list entry by entry. -/
theorem upperChain_lift (U : Finset Point) (e : Point → ℝ → ℝ)
    (he : ∀ p ∈ U, Tendsto (e p) PositiveLimit (𝓝 0)) :
    ∀ᶠ η in PositiveLimit, ∀ S ⊆ U,
      UpperChain (S.image (lift e η)) = (UpperChain S).map (lift e η) := by
  filter_upwards [upperVertices_lift U e he] with η hη S hS
  have hsort := upperChain_increasing (S.image (lift e η))
  have hsort' : ((UpperChain S).map (lift e η)).Pairwise (fun p q => p.1 < q.1) :=
    List.pairwise_map.mpr (upperChain_increasing S)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (h.asymm h').elim) hsort hsort'
  apply (List.perm_ext_iff_of_nodup (hsort.imp fun h heq => h.ne (congrArg Prod.fst heq))
    (hsort'.imp fun h heq => h.ne (congrArg Prod.fst heq))).mpr
  intro q
  rw [mem_upperChain, List.mem_map]
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (upperVertices_subset _ hq)
    exact ⟨p, mem_upperChain.mpr ((hη.2 S hS p hp).mp hq), rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have hv := mem_upperChain.mp hp
    exact (hη.2 S hS p (upperVertices_subset _ hv)).mpr hv

/-- Shrinking replacements are still legal after lifting both sides of a
replacement. This includes a replacement of a single point by the empty chain. -/
theorem shrink_lift (U : Finset Point) (e : Point → ℝ → ℝ)
    (he : ∀ p ∈ U, Tendsto (e p) PositiveLimit (𝓝 0)) :
    ∀ᶠ η in PositiveLimit, ∀ A ⊆ U, ∀ B ⊆ U, upperClosure B ⊆ upperClosure A →
      upperClosure (B.image (lift e η)) ⊆ upperClosure (A.image (lift e η)) := by
  filter_upwards [upperVertices_lift U e he] with η hη A hA B hB hBA
  let AB := A ∪ B
  have hAB : AB ⊆ U := Finset.union_subset hA hB
  have hc : upperClosure AB = upperClosure A := by
    refine (upperClosure_min ?_).antisymm (upperClosure_mono Finset.subset_union_left)
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact subset_upperClosure _ h
    · exact hBA (subset_upperClosure _ h)
  have ha : upperVertices (AB.image (lift e η)) ⊆ A.image (lift e η) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (upperVertices_subset _ hq)
    have hv := (hη.2 AB hAB p hp).mp hq
    have hVA : upperVertices AB = upperVertices A := congrArg (Set.extremePoints ℝ) hc
    exact Finset.mem_image_of_mem _ (upperVertices_subset _ (hVA ▸ hv))
  calc
    upperClosure (B.image (lift e η)) ⊆ upperClosure (AB.image (lift e η)) :=
      upperClosure_mono (Finset.image_subset_image Finset.subset_union_right)
    _ = upperClosure (upperVertices (AB.image (lift e η))) := (upperClosure_upperVertices _).symm
    _ ⊆ upperClosure (A.image (lift e η)) := upperClosure_mono ha

end DCH.Perturb
