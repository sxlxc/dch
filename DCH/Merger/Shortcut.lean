module

public import DCH.Geometry.Chain
import Mathlib.Tactic

/-! The local shortcut condition of §§4.3–4.5. Closed halfplanes and the
topological frontier keep the vertical boundary rays, including singletons. -/

@[expose] public section
noncomputable section
namespace DCH

open Set

/-- A shortcut retains the original two input records defining its nonvertical
line. Its current cutting points can move as the upper closure shrinks. -/
structure Shortcut where
  left : Point
  right : Point
  ordered : left.1 < right.1

namespace Shortcut

def height (h : Shortcut) (x : ℝ) := h.left.2 + edgeSlope h.left h.right * (x-h.left.1)

def halfplane (h : Shortcut) : Set Point := {p | p.2 ≤ h.height p.1}

def extent (h : Shortcut) (B : Set Point) : Set ℝ := {x | (x, h.height x) ∈ B}

def effective (h : Shortcut) (S : Set Point) : Prop := ∃ p ∈ upperVertices S, h.height p.1 < p.2

/-- Test conservativeness only on the cut's own slab. An equal-height contact
is permitted when the cutting line already attains the top of that fibre. -/
def Local (h : Shortcut) (A B : Set Point) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, p.1 = q.1 → h.height p.1 ≤ q.2 →
    p.2 < h.height p.1 ∨ (p.2 ≤ h.height p.1 ∧ q.2 = h.height p.1)

theorem Local.shrink {h : Shortcut} {A A' B B' : Set Point} (hs : h.Local A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : h.Local A' B' :=
  fun p hp q hq => hs p (hA hp) q (hB hq)

theorem continuous_height (h : Shortcut) : Continuous h.height := by
  unfold height
  fun_prop

theorem halfplane_closed (h : Shortcut) : IsClosed h.halfplane :=
  isClosed_le continuous_snd (h.continuous_height.comp continuous_fst)

end Shortcut

def clippedRegion (B : Set Point) (H : Finset Shortcut) : Set Point :=
  B ∩ ⋂ h ∈ H, h.halfplane

/-- The strict vertices of the clipped upper closure. -/
def ClippedChain (S : Set Point) (H : Finset Shortcut) : Set Point :=
  (clippedRegion (upperClosure S) H).extremePoints ℝ

theorem mem_clippedRegion {p : Point} {B : Set Point} {H : Finset Shortcut} :
    p ∈ clippedRegion B H ↔ p ∈ B ∧ ∀ h ∈ H, p.2 ≤ h.height p.1 := by
  simp [clippedRegion, Shortcut.halfplane]

theorem isClosed_upperClosure (S : Finset Point) : IsClosed (upperClosure S) := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have he : upperClosure S = ⋂ t, {p : Point | envelope S h t ≤ dual p t} := by
      ext p
      simp [mem_upperClosure_iff_dual h]
    rw [he]
    apply isClosed_iInter
    intro t
    apply isClosed_le continuous_const
    unfold dual
    fun_prop

private theorem clipped_closed {B : Set Point} (hB : IsClosed B) (H : Finset Shortcut) :
    IsClosed (clippedRegion B H) :=
  hB.inter (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)

private theorem higher_point_of_interior {B : Set Point} {p : Point} (hp : p ∈ interior B) :
    ∃ y > p.2, (p.1, y) ∈ B := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨p.2 + ε/2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  simp [abs_of_pos hε, hε]

/-- Each original opposite point keeps its inside/on/outside classification. -/
theorem clipped_classification {A B : Set Point} {H : Finset Shortcut}
    (hs : ∀ h ∈ H, h.Local A B) {p : Point} (hp : p ∈ A) :
    (p ∈ clippedRegion B H ↔ p ∈ B) ∧
    (p ∈ interior (clippedRegion B H) ↔ p ∈ interior B) := by
  constructor
  · refine ⟨fun h => h.1, fun hB => mem_clippedRegion.mpr ⟨hB, ?_⟩⟩
    intro h hh
    by_contra! hgt
    rcases hs h hh p hp p hB rfl hgt.le with hlt | ⟨hle, _⟩ <;> linarith
  · refine ⟨fun h => interior_mono (show clippedRegion B H ⊆ B from inter_subset_left) h, ?_⟩
    intro hB
    obtain ⟨y, hy, hym⟩ := higher_point_of_interior hB
    have hstrict : ∀ h ∈ H, p.2 < h.height p.1 := by
      intro h hh
      by_contra! hn
      rcases hs h hh p hp (p.1, y) hym rfl (hn.trans hy.le) with hi | ⟨_, he⟩
      · linarith
      · change y = _ at he
        linarith
    let V := ⋂ h ∈ H, {q : Point | q.2 < h.height q.1}
    have hopen : IsOpen V := isOpen_biInter_finset (fun h _ =>
      isOpen_lt continuous_snd (h.continuous_height.comp continuous_fst))
    apply mem_interior.mpr
    refine ⟨interior B ∩ V, ?_, isOpen_interior.inter hopen, ⟨hB, ?_⟩⟩
    · rintro q ⟨hq, hq'⟩
      exact mem_clippedRegion.mpr ⟨interior_subset hq, fun h hh =>
        (show q.2 < h.height q.1 from mem_iInter₂.mp hq' h hh).le⟩
    · exact mem_iInter₂.mpr hstrict

/-- Simultaneous clipping preserves the full common frontier, even at an end
ray or when there are no finite crossings. -/
theorem localClipPreservesGeometry {A B : Finset Point} {HA HB : Finset Shortcut}
    (ha : ∀ h ∈ HA, h.Local (upperClosure B) (upperClosure A))
    (hb : ∀ h ∈ HB, h.Local (upperClosure A) (upperClosure B)) :
    frontier (clippedRegion (upperClosure A) HA) ∩ frontier (clippedRegion (upperClosure B) HB) =
      upperHull A ∩ upperHull B := by
  have hA := isClosed_upperClosure A
  have hB := isClosed_upperClosure B
  ext p
  simp only [upperHull, frontier, (clipped_closed hA HA).closure_eq,
    (clipped_closed hB HB).closure_eq, hA.closure_eq, hB.closure_eq, mem_inter_iff, mem_sdiff]
  constructor
  · rintro ⟨⟨hCA, hiA⟩, hCB, hiB⟩
    have a := (mem_clippedRegion.mp hCA).1
    have b := (mem_clippedRegion.mp hCB).1
    exact ⟨⟨a, fun hi => hiA ((clipped_classification ha b).2.mpr hi)⟩,
      b, fun hi => hiB ((clipped_classification hb a).2.mpr hi)⟩
  · rintro ⟨⟨a, hiA⟩, b, hiB⟩
    have ca := clipped_classification ha b
    have cb := clipped_classification hb a
    exact ⟨⟨ca.1.mpr a, mt ca.2.mp hiA⟩, cb.1.mpr b, mt cb.2.mp hiB⟩

/-- The incident piece goes to a neighbor or down the vertical side at the end.
Two absent neighbors describe the two sides of a singleton. -/
def incidentPiece (r : Point) : Option Point → Set Point
  | none => {p | p.1 = r.1 ∧ p.2 ≤ r.2}
  | some x => segment ℝ r x

namespace Shortcut

/-- A line crosses an incident piece if it contains one of its points. -/
def meets (h : Shortcut) (piece : Set Point) : Prop :=
  ∃ p ∈ piece, p.2 = h.height p.1

private theorem anchor_above {h : Shortcut} {r : Point} {x : Option Point}
    (hm : h.meets (incidentPiece r x)) :
    h.height r.1 ≤ r.2 ∨ ∃ v, x = some v ∧ h.height v.1 ≤ v.2 := by
  obtain ⟨p, hp, he⟩ := hm
  cases x with
  | none =>
    obtain ⟨hx, hy⟩ := hp
    exact Or.inl (by rw [←hx, ←he]; exact hy)
  | some v =>
    by_contra! hn
    have h₁ := hn.1
    have h₂ := hn.2 v rfl
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
    change a*r.2+b*v.2 = h.height (a*r.1+b*v.1) at he
    have hlin : h.height (a*r.1+b*v.1) = a*h.height r.1+b*h.height v.1 := by
      simp only [height]
      linear_combination (h.left.2 - edgeSlope h.left h.right * h.left.1) * -hab
    rcases eq_or_lt_of_le ha with heq | hpos
    · have ha₀ : a = 0 := heq.symm
      have hb₁ : b = 1 := by linarith
      simp [ha₀,hb₁] at he
      linarith
    · have ht := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hpos)
          (mul_le_mul_of_nonneg_left h₂.le hb)
      linarith

end Shortcut

open scoped Classical

/-- Paper Lemma 10. The disjoint horizontal extents give the bound even
when a tested incident piece is a vertical end ray. An anchor above the
line is sufficient, so the bound also holds for ineffective cuts. -/
theorem atMostThreeShortcuts {S : Set Point} {r : Point} {x y : Option Point}
    (hr : r ∈ upperClosure S)
    (hx : ∀ p, x = some p → p ∈ upperClosure S)
    (hy : ∀ p, y = some p → p ∈ upperClosure S)
    (H : Finset Shortcut)
    (hd : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure S))) :
    {h ∈ H | h.meets (incidentPiece r x) ∨ h.meets (incidentPiece r y)}.card ≤ 3 := by
  classical
  let T := H.filter fun h => h.meets (incidentPiece r x) ∨ h.meets (incidentPiece r y)
  let E : Finset ℝ := {r.1, (x.getD r).1, (y.getD r).1}
  have cover (h : Shortcut) (hh : h ∈ T) : ∃ t ∈ E, t ∈ h.extent (upperClosure S) := by
    have takeAnchor (p : Point) (hp : p ∈ upperClosure S) (ht : p.1 ∈ E)
        (hh : h.height p.1 ≤ p.2) : ∃ t ∈ E, t ∈ h.extent (upperClosure S) := by
      obtain ⟨z, hz, hcz⟩ := hp
      exact ⟨p.1, ht, z, hh.trans hz, hcz⟩
    rcases (Finset.mem_filter.mp hh).2 with left | right
    · rcases Shortcut.anchor_above left with hh | ⟨v, hEq, hh⟩
      · exact takeAnchor r hr (by simp [E]) hh
      · exact takeAnchor v (hx v hEq) (by simp [E, hEq]) hh
    · rcases Shortcut.anchor_above right with hh | ⟨v, hEq, hh⟩
      · exact takeAnchor r hr (by simp [E]) hh
      · exact takeAnchor v (hy v hEq) (by simp [E, hEq]) hh
  choose f hf hmem using cover
  let addr (h : T) : E := ⟨f h h.property, hf h h.property⟩
  have inj : Function.Injective addr := by
    intro a b he
    apply Subtype.ext
    by_contra hn
    have eqv : f a a.property = f b b.property := congrArg Subtype.val he
    exact (Set.disjoint_left.mp (hd (Finset.mem_filter.mp a.property).1
      (Finset.mem_filter.mp b.property).1 hn)) (hmem a a.property)
        (eqv.symm ▸ hmem b b.property)
  have hcard : T.card ≤ E.card := by simpa using Fintype.card_le_of_injective addr inj
  apply hcard.trans
  have h₁ := Finset.card_insert_le r.1 ({(x.getD r).1, (y.getD r).1} : Finset ℝ)
  have h₂ := Finset.card_insert_le (x.getD r).1 ({(y.getD r).1} : Finset ℝ)
  simp only [Finset.card_singleton] at h₂
  dsimp [E]
  omega

end DCH
