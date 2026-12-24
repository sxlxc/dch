module

public import DCH.Geometry.Tangents
import Mathlib.Tactic

/-! # Supporting edges and finite chain certificates -/

@[expose] public section

namespace DCH

open Set

/-- Horizontally consecutive points of a finite candidate chain. -/
def Adjacent (C : Set Point) (l r : Point) : Prop :=
  l ∈ C ∧ r ∈ C ∧ l.1 < r.1 ∧ ∀ q ∈ C, l.1 < q.1 → r.1 ≤ q.1

/-- The affine interpolation on a nonvertical chord. -/
noncomputable def edgeHeight (l r : Point) (x : ℝ) : ℝ :=
  l.2 + edgeSlope l r * (x - l.1)

theorem le_edgeHeight_iff (l r q : Point) :
    q.2 ≤ edgeHeight l r q.1 ↔ dual l (edgeSlope l r) ≤ dual q (edgeSlope l r) := by
  unfold dual edgeHeight
  constructor <;> intro h <;> linarith

/-- A point on or below the chord over its closed horizontal span lies
in the upper closure of the endpoints. -/
theorem below_chord_mem {C : Set Point} {l r p : Point} (hl : l ∈ C) (hr : r ∈ C)
    (hlr : l.1 < r.1) (hx : p.1 ∈ Icc l.1 r.1) (hy : p.2 ≤ edgeHeight l r p.1) :
    p ∈ upperClosure C := by
  let a := (r.1-p.1)/(r.1-l.1)
  let b := (p.1-l.1)/(r.1-l.1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hlr).le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlr).le
  have hn : r.1-l.1 ≠ 0 := (sub_pos.mpr hlr).ne'
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  refine ⟨edgeHeight l r p.1, hy, ?_⟩
  have hc := (convex_convexHull ℝ C) (subset_convexHull ℝ C hl)
    (subset_convexHull ℝ C hr) ha hb hab
  convert hc using 1
  apply Prod.ext
  · change p.1 = a*l.1+b*r.1
    dsimp [a,b]
    field_simp
    ring
  · change edgeHeight l r p.1 = a*l.2+b*r.2
    dsimp [a,b,edgeHeight,edgeSlope]
    field_simp
    ring

/-- The supporting line of a consecutive vertex pair bounds the entire closure. -/
theorem upperEdge_support {S : Finset Point} {l r : Point}
    (h : Adjacent (upperVertices S) l r) :
    ∀ p ∈ upperClosure S, p.2 ≤ edgeHeight l r p.1 := by
  intro p hp
  rw [le_edgeHeight_iff]
  rw [← upperClosure_upperVertices] at hp
  refine dual_le_on_upperClosure (S := upperVertices S) ?_ p hp
  intro q hq
  rcases lt_trichotomy q.1 l.1 with h₁ | h₂ | h₃
  · exact (dual_le_left h₁ _).mpr
      (upperVertex_slopes h.1 (upperVertices_subset _ hq) (upperVertices_subset _ h.2.1) h₁ h.2.2.1).le
  · rw [upperVertex_x_injective hq h.1 h₂]
  · rw [dual_eq_slope h.2.2.1]
    rcases eq_or_lt_of_le (h.2.2.2 q hq h₃) with he | hlt
    · rw [upperVertex_x_injective h.2.1 hq he]
    · exact (dual_le_right hlt _).mpr
        (upperVertex_slopes h.2.1 (upperVertices_subset _ h.1) (upperVertices_subset _ hq) h.2.2.1 hlt).le

/-- Exact vertical slices over closed edges, including the endpoint columns. -/
theorem mem_upperClosure_over_edge {S : Finset Point} {l r p : Point}
    (h : Adjacent (upperVertices S) l r) (hx : p.1 ∈ Icc l.1 r.1) :
    p ∈ upperClosure S ↔ p.2 ≤ edgeHeight l r p.1 := by
  exact ⟨upperEdge_support h p, below_chord_mem (upperVertices_subset _ h.1)
    (upperVertices_subset _ h.2.1) h.2.2.1 hx⟩

private theorem adjacent_left {C : Finset Point} {p : Point} (hp : p ∈ C)
    (h : ∃ l ∈ C, l.1 < p.1) : ∃ l, Adjacent C l p := by
  classical
  obtain ⟨l,hl,hm⟩ := (C.filter (fun q => q.1 < p.1)).exists_max_image Prod.fst
    (Finset.filter_nonempty_iff.mpr h)
  obtain ⟨hlc,hlp⟩ := Finset.mem_filter.mp hl
  refine ⟨l,hlc,hp,hlp,fun q hq hlq => ?_⟩
  by_contra! hqp
  exact hlq.not_ge (hm _ (Finset.mem_filter.mpr ⟨hq,hqp⟩))

private theorem adjacent_right {C : Finset Point} {p : Point} (hp : p ∈ C)
    (h : ∃ r ∈ C, p.1 < r.1) : ∃ r, Adjacent C p r := by
  classical
  obtain ⟨r,hr,hm⟩ := (C.filter (fun q => p.1 < q.1)).exists_min_image Prod.fst
    (Finset.filter_nonempty_iff.mpr h)
  obtain ⟨hrc,hpr⟩ := Finset.mem_filter.mp hr
  exact ⟨r,hp,hrc,hpr,fun q hq hpq => hm _ (Finset.mem_filter.mpr ⟨hq,hpq⟩)⟩

/-- Local tests on the candidate chain of inputs. The endpoints enclose every
input abscissa, each selected column contributes its top point, every edge
supports all inputs and each consecutive pair of edges makes a strict turn. -/
structure ChainCertificate (S C : Finset Point) : Prop where
  input : C ⊆ S
  span : ∀ q ∈ S, (∃ l ∈ C, l.1 ≤ q.1) ∧ (∃ r ∈ C, q.1 ≤ r.1)
  top : ∀ p ∈ C, ∀ q ∈ S, q.1 = p.1 → q.2 ≤ p.2
  support : ∀ l r, Adjacent C l r → ∀ q ∈ S, q.2 ≤ edgeHeight l r q.1
  turn : ∀ l p r, Adjacent C l p → Adjacent C p r → edgeSlope p r < edgeSlope l p

/-- The Blueprint's chain criterion. These local tests certify exactly the
irredundant vertex set and equality of the represented geometric regions. -/
theorem upperChain_spec {S C : Finset Point} (h : ChainCertificate S C) :
    (C : Set Point) = upperVertices S ∧ upperClosure C = upperClosure S := by
  classical
  have hcl : upperClosure C = upperClosure S := by
    refine (upperClosure_mono h.input).antisymm (upperClosure_min ?_)
    intro q hq
    by_cases he : ∃ p ∈ C, p.1 = q.1
    · obtain ⟨p,hp,hx⟩ := he
      exact ⟨p.2,h.top _ hp _ hq hx.symm,by rw [← hx]; exact subset_convexHull ℝ _ hp⟩
    · obtain ⟨⟨u,hu,huq⟩,⟨v,hv,hqv⟩⟩ := h.span q hq
      obtain ⟨l,hl,hmax⟩ := (C.filter (fun p => p.1 ≤ q.1)).exists_max_image Prod.fst
        (Finset.filter_nonempty_iff.mpr ⟨u,hu,huq⟩)
      obtain ⟨hlc,hlq⟩ := Finset.mem_filter.mp hl
      have hqv' := lt_of_le_of_ne hqv (fun e => he ⟨v,hv,e.symm⟩)
      obtain ⟨r,hr⟩ := adjacent_right hlc ⟨v,hv,hlq.trans_lt hqv'⟩
      have hqr : q.1 ≤ r.1 := by
        by_contra! hlt
        exact hr.2.2.1.not_ge (hmax r (Finset.mem_filter.mpr ⟨hr.2.1,hlt.le⟩))
      exact below_chord_mem hlc hr.2.1 hr.2.2.1 ⟨hlq,hqr⟩ (h.support _ _ hr _ hq)
  refine ⟨Subset.antisymm ?_ ?_, hcl⟩
  · intro p hp
    apply upperVertex_iff_slopes.mpr
    refine ⟨h.input hp, ?_, ?_⟩
    · intro q hq hx hn
      exact lt_of_le_of_ne (h.top _ hp _ hq hx) fun he => hn (Prod.ext hx he)
    · intro a ha b hb hap hpb
      obtain ⟨u,hu,hua⟩ := (h.span a ha).1
      obtain ⟨v,hv,hbv⟩ := (h.span b hb).2
      obtain ⟨l,hl⟩ := adjacent_left hp ⟨u,hu,hua.trans_lt hap⟩
      obtain ⟨r,hr⟩ := adjacent_right hp ⟨v,hv,hpb.trans_le hbv⟩
      have ha' := (le_edgeHeight_iff _ _ _).mp (h.support _ _ hl a ha)
      rw [dual_eq_slope hl.2.2.1] at ha'
      have hb' := (le_edgeHeight_iff _ _ _).mp (h.support _ _ hr b hb)
      exact ((dual_le_right hpb _).mp hb').trans_lt
        ((h.turn _ _ _ hl hr).trans_le ((dual_le_left hap _).mp ha'))
  · change (upperClosure S).extremePoints ℝ ⊆ C
    rw [← hcl]
    exact upperVertices_subset _

end DCH
