module

public import DCH.Geometry
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Tactic

@[expose] public section

namespace DCH.Envelope

/-- Closed activity set. For a query line outside the block the same formula
gives its feasible times below the envelope. An empty block imposes no bound. -/
def activity (B : Finset Point) (q : Point) : Set ℝ :=
  {t | ∀ a ∈ B, dual q t ≤ dual a t}

theorem mem_activity {B : Finset Point} (hB : B.Nonempty) (q : Point) (t : ℝ) :
    t ∈ activity B q ↔ dual q t ≤ envelope B hB t := le_envelope_iff.symm

theorem active_iff_eq {B : Finset Point} {q : Point} (hq : q ∈ B) (t : ℝ) :
    t ∈ activity B q ↔ dual q t = envelope B ⟨q, hq⟩ t := by
  rw [mem_activity ⟨q, hq⟩]
  exact ⟨fun h => h.antisymm (envelope_le hq t), fun h => h.le⟩

theorem activity_antitone {B C : Finset Point} (h : B ⊆ C) (q : Point) :
    activity C q ⊆ activity B q := fun _ ht a ha => ht a (h ha)

theorem activity_union (B C : Finset Point) (q : Point) :
    activity (B ∪ C) q = activity B q ∩ activity C q := by
  ext t
  simp [activity, or_imp, forall_and]

theorem activity_between {B : Finset Point} {q : Point} {x y t : ℝ}
    (hx : x ∈ activity B q) (hy : y ∈ activity B q) (hxt : x ≤ t) (hty : t ≤ y) :
    t ∈ activity B q := by
  intro a ha
  have hl := hx a ha
  have hr := hy a ha
  unfold dual at *
  rcases le_total a.1 q.1 with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hty)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxt)]

theorem activity_closed (B : Finset Point) (q : Point) : IsClosed (activity B q) := by
  change IsClosed {t | ∀ a ∈ B, dual q t ≤ dual a t}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro _
  exact isClosed_le (by unfold dual; fun_prop) (by unfold dual; fun_prop)

theorem activity_ordConnected (B : Finset Point) (q : Point) : (activity B q).OrdConnected :=
  ⟨fun _ hx _ hy _ ht => activity_between hx hy ht.1 ht.2⟩

end DCH.Envelope

namespace DCH.Kinetic

open Envelope

/-- For one deletion-only block lifetime a surviving line cannot be scanned
over twice, even if the later deletions have changed its activity endpoints. -/
theorem scanned_at_most_once {B C : Finset Point} (hCB : C ⊆ B) {a : Point}
    {s t u v : ℝ} (htu : t ≤ u) (hne : (activity B a).Nonempty)
    (hscan : activity B a ⊆ Set.Ioo s t) : ¬ activity C a ⊆ Set.Ioo u v := by
  obtain ⟨x, hx⟩ := hne
  intro hscan'
  exact (not_lt_of_ge ((hscan hx).2.le.trans htu)) (hscan' (activity_antitone hCB a hx)).1

/-- A line newly active at the end of a forward scan could not have been
active in an earlier version of the same block before that scan started. -/
theorem new_answer_of_scan {B C : Finset Point} (hCB : C ⊆ B) {a : Point}
    {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) (h₁ : t ∉ activity C a)
    (h₂ : u ∈ activity C a) : s ∉ activity B a :=
  fun h => h₁ (activity_between (activity_antitone hCB a h) h₂ hst htu)

end DCH.Kinetic

namespace DCH.Parametric

open Envelope

/-- Corrected paper Lemma 9, including ties at the slab boundaries. Lower
envelope agreement at the left separator suffices for the right-contact query.
The dual statement uses the right separator for the left-contact query. -/
theorem right_contact_in_slab {S T : Finset Point} (hTS : T ⊆ S) (hT : T.Nonempty)
    {q : Point} {t₁ t₂ t t' : ℝ}
    (agree : envelope T hT t₁ = envelope S (hT.mono hTS) t₁)
    (right : IsGreatest (activity S q) t) (right' : IsGreatest (activity T q) t')
    (slab : t' ∈ Set.Icc t₁ t₂) : t ∈ Set.Icc t₁ t₂ := by
  have hsub := activity_antitone hTS q
  refine ⟨?_, (right'.2 (hsub right.1)).trans slab.2⟩
  by_contra! h
  have h₁ := activity_between (hsub right.1) right'.1 h.le slab.1
  rw [mem_activity hT, agree, ← mem_activity] at h₁
  exact h.not_ge (right.2 h₁)

theorem left_contact_in_slab {S T : Finset Point} (hTS : T ⊆ S) (hT : T.Nonempty)
    {q : Point} {t₁ t₂ t t' : ℝ}
    (agree : envelope T hT t₂ = envelope S (hT.mono hTS) t₂)
    (left : IsLeast (activity S q) t) (left' : IsLeast (activity T q) t')
    (slab : t' ∈ Set.Icc t₁ t₂) : t ∈ Set.Icc t₁ t₂ := by
  have hsub := activity_antitone hTS q
  refine ⟨slab.1.trans (left'.2 (hsub left.1)), ?_⟩
  by_contra! h
  have h₂ := activity_between left'.1 (hsub left.1) slab.2 h.le
  rw [mem_activity hT, agree, ← mem_activity] at h₂
  exact h.not_ge (left.2 h₂)

end DCH.Parametric
