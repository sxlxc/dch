module

public import DCH.Merger.HiddenBridge
import Mathlib.Tactic

/-! # Polarity of the outer arc under an old bridge

A locally outside vertex between a bridge's contacts determines the
polarity of the entire interval from its column to the contact on its
own chain. The argument uses the same supporting slope for both inputs.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

private theorem interpolate_support {C : Set Point} (convex : Convex ℝ C) {a b : Point}
    (ha : a ∈ C) (hb : b ∈ C) (t : ℝ) {x : ℝ} (hx : x ∈ uIcc a.1 b.1) :
    ∃ w ∈ C, w.1 = x ∧ dual w t ≤ max (dual a t) (dual b t) := by
  rw [←segment_eq_uIcc] at hx
  obtain ⟨u,v,hu,hv,addv,he⟩ := hx
  refine ⟨u • a+v • b,convex ha hb hu hv addv,he,?_⟩
  have lin : dual (u • a+v • b) t = u*dual a t+v*dual b t := by
    unfold dual
    change (u*a.1+v*b.1)*t-(u*a.2+v*b.2)=_
    ring
  rw [lin]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (dual a t) (dual b t)) hu
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (dual a t) (dual b t)) hv
  simpa only [←add_mul,addv,one_mul] using add_le_add h₁ h₂

/-- A shared supporting direction controls the order of both roofs between
the outside source and its own contact. Either chain can be the one on the
left. Equal source and endpoint columns are allowed. -/
theorem protected_arc_above {A B : Finset Point} {other src dst : Point} {t : ℝ}
    (dstA : dst ∈ A) (otherB : other ∈ B) (srcA : src ∈ upperClosure A) (outside : src ∉ upperClosure B)
    (supportA : ∀ p ∈ A, dual dst t ≤ dual p t) (supportB : ∀ p ∈ B, dual other t ≤ dual p t)
    (between : src.1 ∈ uIcc other.1 dst.1) :
    ∀ q ∈ upperClosure B, q.1 ∈ uIcc src.1 dst.1 → ∃ v ∈ upperClosure A, v.1 = q.1 ∧ q.2 < v.2 := by
  intro q hq span
  have xs : src.1 ∈ uIcc other.1 q.1 := by
    rcases le_total other.1 dst.1 with ord | ord
    · rw [uIcc_of_le ord] at between
      rw [uIcc_of_le between.2] at span
      rw [uIcc_of_le (between.1.trans span.1)]
      exact ⟨between.1,span.1⟩
    · rw [uIcc_of_ge ord] at between
      rw [uIcc_of_ge between.1] at span
      rw [uIcc_of_ge (span.2.trans between.2)]
      exact ⟨span.2,between.2⟩
  obtain ⟨u,ub,ue,du⟩ := interpolate_support (convex_upperClosure B) (subset_upperClosure _ otherB) hq t xs
  obtain ⟨v,va,ve,dv⟩ := interpolate_support (convex_upperClosure A) srcA (subset_upperClosure _ dstA) t span
  rw [max_eq_right (dual_le_on_upperClosure supportB _ hq)] at du
  rw [max_eq_left (dual_le_on_upperClosure supportA _ srcA)] at dv
  have above : u.2 < src.2 := by
    by_contra! no
    obtain ⟨y,hy,hm⟩ := ub
    exact outside ⟨y,no.trans hy,ue ▸ hm⟩
  have low : q.2 < v.2 := by
    unfold dual at du dv
    rw [ue] at du
    rw [ve] at dv
    linarith
  exact ⟨v,va,ve,low⟩

theorem protected_arc_outer {A B : Finset Point} {other src dst : Point} {t : ℝ}
    (dstA : dst ∈ A) (otherB : other ∈ B) (srcA : src ∈ upperClosure A) (outside : src ∉ upperClosure B)
    (supportA : ∀ p ∈ A, dual dst t ≤ dual p t) (supportB : ∀ p ∈ B, dual other t ≤ dual p t)
    (between : src.1 ∈ uIcc other.1 dst.1) :
    ∀ q ∈ upperClosure B, q.1 ∈ uIcc src.1 dst.1 → q ∈ upperClosure A := by
  intro q hq hx
  obtain ⟨v,va,ve,low⟩ := protected_arc_above dstA otherB srcA outside supportA supportB between q hq hx
  obtain ⟨y,hy,hm⟩ := va
  exact ⟨y,low.le.trans hy,ve ▸ hm⟩

/-- No new equality can start a search in the strict interior of an
unchanged protected outer arc. Shrinkage of the opposite closure is sufficient. -/
theorem no_equality_in_protected_arc {A B B' : Finset Point} {other src dst e : Point} {t : ℝ}
    (dstA : dst ∈ A) (otherB : other ∈ B) (srcA : src ∈ upperClosure A) (outside : src ∉ upperClosure B)
    (supportA : ∀ p ∈ A, dual dst t ≤ dual p t) (supportB : ∀ p ∈ B, dual other t ≤ dual p t)
    (between : src.1 ∈ uIcc other.1 dst.1) (shrink : upperClosure B' ⊆ upperClosure B)
    (eA : e ∈ upperHull A) (eB : e ∈ upperHull B') : e.1 ∉ Ioo (min src.1 dst.1) (max src.1 dst.1) := by
  intro inside
  have be : e ∈ upperClosure B' := (isClosed_upperClosure B').closure_eq ▸ eB.1
  obtain ⟨v,va,ve,lower⟩ := protected_arc_above dstA otherB srcA outside supportA supportB between e
    (shrink be) ⟨inside.1.le,inside.2.le⟩
  have sd := (Overlay.closure_iff_roof.mp srcA).1
  have dd := (Overlay.closure_iff_roof.mp (subset_upperClosure A dstA)).1
  have inner : Overlay.InnerSpan (UpperChain A) e.1 := by
    rcases le_total src.1 dst.1 with le | le
    · rw [min_eq_left le,max_eq_right le] at inside
      obtain ⟨l,hl,lx⟩ := sd.1
      obtain ⟨r,hr,xr⟩ := dd.2
      exact ⟨⟨l,hl,lx.trans_lt inside.1⟩,r,hr,inside.2.trans_le xr⟩
    · rw [min_eq_right le,max_eq_left le] at inside
      obtain ⟨l,hl,lx⟩ := dd.1
      obtain ⟨r,hr,xr⟩ := sd.2
      exact ⟨⟨l,hl,lx.trans_lt inside.1⟩,r,hr,inside.2.trans_le xr⟩
  apply eA.2
  refine Overlay.interior_iff_roof.mpr ⟨inner,lower.trans_le ?_⟩
  rw [←ve]
  exact (Overlay.closure_iff_roof.mp va).2

/-- Specialization to an old union edge with one endpoint on each side.
The neighboring outside endpoint of the old equality edge establishes
the old polarity needed by the overshoot-credit theorem. -/
theorem bridge_outer_right {A B : Finset Point} {l p r : Point}
    (edge : Adjacent (upperVertices (A ∪ B : Finset Point)) l r)
    (lb : l ∈ B) (ra : r ∈ A) (pa : p ∈ upperClosure A) (out : p ∉ upperClosure B)
    (span : p.1 ∈ Icc l.1 r.1) :
    ∀ q ∈ upperClosure B, q.1 ∈ Icc p.1 r.1 → q ∈ upperClosure A := by
  let t := edgeSlope l r
  have support (q : Point) (hq : q ∈ A ∪ B) : dual l t ≤ dual q t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hq))
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  simpa only [uIcc_of_le span.2] using protected_arc_outer ra lb pa out
    (fun q hq => same ▸ support q (Finset.mem_union_left _ hq)) (fun q hq => support q (Finset.mem_union_right _ hq))
    ((uIcc_of_le edge.2.2.1.le) ▸ span)

theorem bridge_outer_left {A B : Finset Point} {l p r : Point}
    (edge : Adjacent (upperVertices (A ∪ B : Finset Point)) l r)
    (la : l ∈ A) (rb : r ∈ B) (pa : p ∈ upperClosure A) (out : p ∉ upperClosure B)
    (span : p.1 ∈ Icc l.1 r.1) :
    ∀ q ∈ upperClosure B, q.1 ∈ Icc l.1 p.1 → q ∈ upperClosure A := by
  let t := edgeSlope l r
  have support (q : Point) (hq : q ∈ A ∪ B) : dual l t ≤ dual q t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hq))
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  simpa only [uIcc_of_ge span.1] using protected_arc_outer la rb pa out
    (fun q hq => support q (Finset.mem_union_left _ hq)) (fun q hq => same ▸ support q (Finset.mem_union_right _ hq))
    ((uIcc_of_ge edge.2.2.1.le) ▸ span)

end DCH.Merger
