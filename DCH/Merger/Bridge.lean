module

public import DCH.Geometry.Edges
import Mathlib.Tactic

/-! # The common upper bridge between horizontally separated finite chains -/

@[expose] public section

namespace DCH.Merger

open Set

/-- Horizontal separation of the complete left and right chains. -/
def Separated (U V : Finset Point) : Prop := ∀ a ∈ U, ∀ b ∈ V, a.1 < b.1

/-- A bridge slope is simultaneously attained by a left and a right contact.
Each of the contacts supports its own chain. -/
structure BridgeContacts (U V : Finset Point) (a b : Point) (t : ℝ) : Prop where
  mem_left : a ∈ U
  mem_right : b ∈ V
  meet : dual a t = dual b t
  left : ∀ p ∈ U, dual a t ≤ dual p t
  right : ∀ p ∈ V, dual b t ≤ dual p t

/-- Finite minimax construction of a common upper bridge. Each left input
first maximizes its slope to the right set. The smallest of these maxima
gives a supporting slope on both sets. -/
theorem exists_separated_bridge {U V : Finset Point} (hU : U.Nonempty) (hV : V.Nonempty)
    (hsep : Separated U V) : ∃ a b t, BridgeContacts U V a b t := by
  let M (a : Point) := V.sup' hV (edgeSlope a)
  obtain ⟨a,ha,hmin⟩ := U.exists_min_image M hU
  obtain ⟨b,hb,hmax⟩ := V.exists_max_image (edgeSlope a) hV
  have eqmax (p : Point) (b' : Point) (hb' : b' ∈ V)
      (hm : ∀ v ∈ V, edgeSlope p v ≤ edgeSlope p b') : M p = edgeSlope p b' :=
    le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' _ hb')
  have he := eqmax a b hb hmax
  let t := edgeSlope a b
  have hmeet : dual a t = dual b t := dual_eq_slope (hsep a ha b hb)
  have hright (q : Point) (hq : q ∈ V) : dual a t ≤ dual q t :=
    (dual_le_right (hsep a ha q hq) t).mpr (hmax _ hq)
  refine ⟨a,b,t,ha,hb,hmeet,?_,fun q hq => hmeet ▸ hright q hq⟩
  intro p hp
  obtain ⟨v,hv,hm⟩ := V.exists_max_image (edgeSlope p) hV
  have htv : t ≤ edgeSlope p v := by
    rw [← eqmax p v hv hm]
    exact he.ge.trans (hmin p hp)
  exact (hright _ hv).trans ((dual_le_left (hsep p hp v hv) t).mpr htv)

/-- Subtracting the dual lower-envelope values produces a strictly increasing
function of time. No continuity or generic-position premise is needed. -/
theorem envelope_gap_strictMono {U V : Finset Point} (hU : U.Nonempty) (hV : V.Nonempty)
    (hsep : Separated U V) :
    StrictMono (fun t => envelope V hV t - envelope U hU t) := by
  intro s t hst
  obtain ⟨a,ha,has⟩ := envelope_attained U hU s
  obtain ⟨b,hb,hbt⟩ := envelope_attained V hV t
  have h₁ := envelope_le ha t
  have h₂ := envelope_le hb s
  change envelope V hV s - envelope U hU s < envelope V hV t - envelope U hU t
  rw [← has,← hbt]
  unfold dual at *
  nlinarith [mul_pos (sub_pos.mpr (hsep a ha b hb)) (sub_pos.mpr hst)]

theorem BridgeContacts.gap_eq_zero {U V : Finset Point} {a b : Point} {t : ℝ}
    (h : BridgeContacts U V a b t) :
    envelope V ⟨b,h.mem_right⟩ t - envelope U ⟨a,h.mem_left⟩ t = 0 := by
  have heU := le_antisymm (le_envelope_iff.mpr h.left) (envelope_le h.mem_left t)
  have heV := le_antisymm (le_envelope_iff.mpr h.right) (envelope_le h.mem_right t)
  rw [← heU,← heV,h.meet,sub_self]

theorem separated_bridge_unique_slope {U V : Finset Point} (hsep : Separated U V)
    {a b a' b' : Point} {s t : ℝ} (h : BridgeContacts U V a b s)
    (h' : BridgeContacts U V a' b' t) : s = t :=
  (envelope_gap_strictMono ⟨a,h.mem_left⟩ ⟨b,h.mem_right⟩ hsep).injective
    (h.gap_eq_zero.trans h'.gap_eq_zero.symm)

/-- The four direction tests can work with the signs of the gap at the
incident slopes. A negative sign means the bridge slope lies strictly later. -/
theorem BridgeContacts.gap_sign {U V : Finset Point} {a b : Point} {t : ℝ}
    (h : BridgeContacts U V a b t) (hsep : Separated U V) (s : ℝ) :
    (envelope V ⟨b,h.mem_right⟩ s < envelope U ⟨a,h.mem_left⟩ s ↔ s < t) ∧
    (envelope U ⟨a,h.mem_left⟩ s < envelope V ⟨b,h.mem_right⟩ s ↔ t < s) := by
  have hmono := envelope_gap_strictMono ⟨a,h.mem_left⟩ ⟨b,h.mem_right⟩ hsep
  have hneg := hmono.lt_iff_lt (a := s) (b := t)
  have hpos := hmono.lt_iff_lt (a := t) (b := s)
  rw [h.gap_eq_zero] at hneg hpos
  exact ⟨sub_neg.symm.trans hneg, sub_pos.symm.trans hpos⟩

private theorem contact_before {S : Finset Point} {a l r : Point} (ha : a ∈ S) {t : ℝ}
    (hmin : ∀ p ∈ S, dual a t ≤ dual p t) (e : Adjacent (upperVertices S) l r)
    (ht : edgeSlope l r < t) : a.1 < r.1 := by
  have hl := upperVertices_subset _ e.1
  have he : dual l (edgeSlope l r) = envelope S ⟨l,hl⟩ (edgeSlope l r) :=
    le_antisymm (le_envelope_iff.mpr (fun q hq =>
      (le_edgeHeight_iff _ _ _).mp (upperEdge_support e q (subset_upperClosure _ hq))))
      (envelope_le hl _)
  have ha' := le_antisymm (le_envelope_iff.mpr hmin) (envelope_le ha t)
  exact (active_antitone hl ha ht he ha').trans_lt e.2.2.1

private theorem contact_after {S : Finset Point} {a l r : Point} (ha : a ∈ S) {t : ℝ}
    (hmin : ∀ p ∈ S, dual a t ≤ dual p t) (e : Adjacent (upperVertices S) l r)
    (ht : t < edgeSlope l r) : l.1 < a.1 := by
  have hr := upperVertices_subset _ e.2.1
  have he : dual r (edgeSlope l r) = envelope S ⟨r,hr⟩ (edgeSlope l r) :=
    le_antisymm (le_envelope_iff.mpr (fun q hq => by
      rw [← dual_eq_slope e.2.2.1]
      exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support e q (subset_upperClosure _ hq))))
      (envelope_le hr _)
  have ha' := le_antisymm (le_envelope_iff.mpr hmin) (envelope_le ha t)
  exact e.2.2.1.trans_le (active_antitone ha hr ht ha' he)

/-- The candidate chord is steeper than the edge just to the left of its
left endpoint. A single orientation test forces a leftward move. -/
theorem bridge_move_left_outer {U V : Finset Point} {a b l p q : Point} {t : ℝ}
    (h : BridgeContacts U V a b t) (sep : Separated U V)
    (e : Adjacent (upperVertices U) l p) (hq : q ∈ V)
    (hs : edgeSlope l p < edgeSlope p q) : a.1 < p.1 := by
  have hp := upperVertices_subset _ e.2.1
  have hgap : envelope V ⟨b,h.mem_right⟩ (edgeSlope l p) <
      envelope U ⟨a,h.mem_left⟩ (edgeSlope l p) := by
    apply (envelope_le hq _).trans_lt
    apply lt_of_lt_of_le (b := dual p (edgeSlope l p))
    · exact (dual_lt_left (sep p hp q hq) _).mpr hs
    · apply le_envelope_iff.mpr
      intro v hv
      rw [← dual_eq_slope e.2.2.1]
      exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support e v (subset_upperClosure _ hv))
  exact contact_before h.mem_left h.left e ((h.gap_sign sep _).1.mp hgap)

/-- The candidate chord is flatter than the edge just to the right of its
right endpoint. A single orientation test forces a rightward move. -/
theorem bridge_move_right_outer {U V : Finset Point} {a b p q r : Point} {t : ℝ}
    (h : BridgeContacts U V a b t) (sep : Separated U V)
    (hp : p ∈ U) (e : Adjacent (upperVertices V) q r)
    (hs : edgeSlope p q < edgeSlope q r) : q.1 < b.1 := by
  have hq := upperVertices_subset _ e.1
  have hgap : envelope U ⟨a,h.mem_left⟩ (edgeSlope q r) <
      envelope V ⟨b,h.mem_right⟩ (edgeSlope q r) := by
    apply (envelope_le hp _).trans_lt
    apply lt_of_lt_of_le (b := dual q (edgeSlope q r))
    · exact (dual_lt_right (sep p hp q hq) _).mpr hs
    · apply le_envelope_iff.mpr
      exact fun v hv => (le_edgeHeight_iff _ _ _).mp (upperEdge_support e v (subset_upperClosure _ hv))
  exact contact_after h.mem_right h.right e ((h.gap_sign sep _).2.mp hgap)

/-- If the right candidate supports its chain while the outgoing edge at the
left candidate is too steep, the left contact must advance. -/
theorem bridge_move_left_inner {U V : Finset Point} {a b p p' q : Point} {t : ℝ}
    (h : BridgeContacts U V a b t) (sep : Separated U V)
    (e : Adjacent (upperVertices U) p p') (hq : q ∈ V)
    (hsupp : ∀ v ∈ V, dual q (edgeSlope p q) ≤ dual v (edgeSlope p q))
    (hs : edgeSlope p q < edgeSlope p p') : p.1 < a.1 := by
  let s := edgeSlope p q
  have hp := upperVertices_subset _ e.1
  have hp' := upperVertices_subset _ e.2.1
  have hqmin := le_antisymm (le_envelope_iff.mpr hsupp) (envelope_le hq s)
  have hgap : envelope U ⟨a,h.mem_left⟩ s < envelope V ⟨b,h.mem_right⟩ s := by
    rw [← hqmin, ← dual_eq_slope (sep p hp q hq)]
    exact (envelope_le hp' s).trans_lt ((dual_lt_left e.2.2.1 s).mpr hs)
  exact contact_after h.mem_left h.left e (((h.gap_sign sep s).2.mp hgap).trans hs)

/-- If the left candidate supports its chain while the incoming edge at the
right candidate is too flat, the right contact must move left. -/
theorem bridge_move_right_inner {U V : Finset Point} {a b p q' q : Point} {t : ℝ}
    (h : BridgeContacts U V a b t) (sep : Separated U V)
    (hp : p ∈ U) (e : Adjacent (upperVertices V) q' q)
    (hsupp : ∀ v ∈ U, dual p (edgeSlope p q) ≤ dual v (edgeSlope p q))
    (hs : edgeSlope q' q < edgeSlope p q) : b.1 < q.1 := by
  let s := edgeSlope p q
  have hq := upperVertices_subset _ e.2.1
  have hq' := upperVertices_subset _ e.1
  have hpmin := le_antisymm (le_envelope_iff.mpr hsupp) (envelope_le hp s)
  have hgap : envelope V ⟨b,h.mem_right⟩ s < envelope U ⟨a,h.mem_left⟩ s := by
    rw [← hpmin, dual_eq_slope (sep p hp q hq)]
    exact (envelope_le hq' s).trans_lt ((dual_lt_right e.2.2.1 s).mpr hs)
  exact contact_before h.mem_right h.right e (hs.trans ((h.gap_sign sep s).1.mp hgap))

/-- When both candidates turn inward, compare their incident supporting lines
at any strictly separating abscissa. This constant-size test selects a strict
direction on one chain. The open horizontal gap makes the sign strict even
if several vertices of the union are collinear. -/
theorem bridge_move_both_inner {U V : Finset Point} {a b p u v q : Point} {t z : ℝ}
    (h : BridgeContacts U V a b t)
    (eU : Adjacent (upperVertices U) p u) (eV : Adjacent (upperVertices V) v q)
    (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    (hs : edgeSlope v q < edgeSlope p u) :
    if edgeHeight v q z ≤ edgeHeight p u z then p.1 < a.1 else b.1 < q.1 := by
  have sep : Separated U V := fun x hx y hy => (left x hx).trans (right y hy)
  have hp := upperVertices_subset _ eU.1
  have hv := upperVertices_subset _ eV.1
  split
  next htest =>
    apply contact_after h.mem_left h.left eU
    apply (h.gap_sign sep _).2.mp
    apply (envelope_le hp _).trans_lt
    apply lt_envelope_iff.mpr
    intro x hx
    have hsupp := upperEdge_support eV x (subset_upperClosure _ hx)
    have hprod := mul_pos (sub_pos.mpr hs) (sub_pos.mpr (right _ hx))
    unfold edgeHeight at hsupp htest
    unfold dual
    linarith
  next htest =>
    apply contact_before h.mem_right h.right eV
    apply (h.gap_sign sep _).1.mp
    apply (envelope_le hv _).trans_lt
    apply lt_envelope_iff.mpr
    intro x hx
    have hsupp := upperEdge_support eU x (subset_upperClosure _ hx)
    have hprod := mul_pos (sub_pos.mpr hs) (sub_pos.mpr (left _ hx))
    unfold edgeHeight at hsupp htest
    unfold dual
    linarith

end DCH.Merger
