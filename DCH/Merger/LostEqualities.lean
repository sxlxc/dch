module

public import DCH.Merger.ClippedPieces
import Mathlib.Tactic

/-! # The number of equality points lost on an edited pair of edges

A nonvertical line that passes through the interior of the opposite closed
convex region has at most two boundary contacts. If it misses the interior,
its entire intersection is a closed boundary segment, allowing for one point
or the empty case. This is the distinction needed when charging a lost
coincident stretch as one event in place of isolated crossings.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

def linePoint (m k x : ℝ) : Point := (x,m*x+k)

private theorem between_on_line {m k a b x : ℝ} (lo : a < x) (hi : x < b) :
    linePoint m k x ∈ openSegment ℝ (linePoint m k a) (linePoint m k b) := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have den := sub_pos.mpr (lo.trans hi)
  have hu : 0 < u := div_pos (sub_pos.mpr hi) den
  have hv : 0 < v := div_pos (sub_pos.mpr lo) den
  have huv : u+v=1 := by dsimp [u,v]; field_simp; ring
  have hx : u*a+v*b=x := by dsimp [u,v]; field_simp; ring
  exact ⟨u,v,hu,hv,huv,Prod.ext hx (by
    change u*(m*a+k)+v*(m*b+k) = m*x+k
    linear_combination m*hx + k*huv)⟩

private theorem line_interval {T : Finset Point} {H : Finset Shortcut} (m k : ℝ)
    (ne : (lineDomain (clippedRegion (upperClosure T) H) m k).Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ lineDomain (clippedRegion (upperClosure T) H) m k = Icc a b := by
  let B := clippedRegion (upperClosure T) H
  let X := lineDomain B m k
  have closed : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  obtain ⟨R,hR⟩ := outer_bounds T
  have low : BddBelow X := ⟨-R,fun x hx => (hR _ (mem_clippedRegion.mp hx).1).1⟩
  have high : BddAbove X := ⟨R,fun x hx => (hR _ (mem_clippedRegion.mp hx).1).2.1⟩
  have lo := (lineDomain_closed closed m k).isLeast_csInf ne low
  have hi := (lineDomain_closed closed m k).isGreatest_csSup ne high
  have convex := lineDomain_convex (convex_clippedRegion (convex_upperClosure T) H) m k
  refine ⟨sInf X,sSup X,lo.2 hi.1,?_⟩
  ext x
  exact ⟨fun hx => ⟨lo.2 hx,hi.2 hx⟩,fun hx => convex.ordConnected.out lo.1 hi.1 hx⟩

private theorem frontier_bound {T : Finset Point} {H : Finset Shortcut} {m k a b : ℝ}
    (span : lineDomain (clippedRegion (upperClosure T) H) m k = Icc a b)
    {v : ℝ} (inter : linePoint m k v ∈ interior (clippedRegion (upperClosure T) H))
    {x : ℝ} (front : linePoint m k x ∈ frontier (clippedRegion (upperClosure T) H)) :
    x=a ∨ x=b := by
  let B := clippedRegion (upperClosure T) H
  have closed : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have hconv := convex_clippedRegion (convex_upperClosure T) H
  have hx : x ∈ Icc a b := span ▸ (show x ∈ lineDomain B m k from closed.closure_eq ▸ front.1)
  have hab := hx.1.trans hx.2
  have extA : linePoint m k a ∈ B := (show a ∈ lineDomain B m k by rw [span]; exact ⟨le_rfl,hab⟩)
  have extB : linePoint m k b ∈ B := (show b ∈ lineDomain B m k by rw [span]; exact ⟨hab,le_rfl⟩)
  by_contra! ne
  have left := lt_of_le_of_ne hx.1 ne.1.symm
  have right := lt_of_le_of_ne hx.2 ne.2
  rcases lt_trichotomy x v with before|rfl|after
  · exact front.2 (hconv.openSegment_self_interior_subset_interior extA inter (between_on_line left before))
  · exact front.2 inter
  · exact front.2 (hconv.openSegment_interior_self_subset_interior inter extB (between_on_line after right))

/-- For each finite nonvertical line, its intersection with the clipped
upper hull is empty, one connected closed stretch, or at most two points.
The second case includes tangencies and whole coincident edges. -/
theorem line_equalities {T : Finset Point} {H : Finset Shortcut} (m k : ℝ) :
    let B := clippedRegion (upperClosure T) H
    let X := {x : ℝ | linePoint m k x ∈ frontier B}
    X = ∅ ∨ (∃ a b, a ≤ b ∧ X = Icc a b) ∨ ∃ a b : ℝ, X ⊆ {a,b} := by
  let B := clippedRegion (upperClosure T) H
  have closed : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  by_cases ne : (lineDomain B m k).Nonempty
  · obtain ⟨a,b,ord,span⟩ := line_interval m k ne
    by_cases inner : ∃ x, linePoint m k x ∈ interior B
    · obtain ⟨x,hx⟩ := inner
      exact .inr (.inr ⟨a,b,fun t ht => by simpa using frontier_bound span hx ht⟩)
    · refine .inr (.inl ⟨a,b,ord,?_⟩)
      rw [←span]
      ext x
      change linePoint m k x ∈ frontier B ↔ linePoint m k x ∈ B
      rw [frontier,closed.closure_eq]
      exact ⟨And.left,fun h => ⟨h,fun hv => inner ⟨x,hv⟩⟩⟩
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun x hx => ne ⟨x,closed.closure_eq ▸ hx.1⟩

/-- The two transverse incident segments of an ordinary interior splice
lose at most four isolated equality coordinates in total. -/
theorem atMostFourLostEqualities {T : Finset Point} {H : Finset Shortcut}
    (m k n h : ℝ) (hits : Finset Point)
    (line₁ : ∃ x, linePoint m k x ∈ interior (clippedRegion (upperClosure T) H))
    (line₂ : ∃ x, linePoint n h x ∈ interior (clippedRegion (upperClosure T) H))
    (meet : ∀ p ∈ hits, p ∈ frontier (clippedRegion (upperClosure T) H) ∧
      (p = linePoint m k p.1 ∨ p = linePoint n h p.1)) : hits.card ≤ 4 := by
  let B := clippedRegion (upperClosure T) H
  have bound (s t : ℝ) (ht : ∃ x, linePoint s t x ∈ interior B) :
      ∃ F : Finset Point, F.card ≤ 2 ∧ ∀ p ∈ frontier B, p = linePoint s t p.1 → p ∈ F := by
    obtain ⟨x,hx⟩ := ht
    obtain ⟨a,b,_,sp⟩ := line_interval s t (show (lineDomain B s t).Nonempty from ⟨x,show linePoint s t x ∈ B from interior_subset hx⟩)
    refine ⟨{linePoint s t a,linePoint s t b},Finset.card_le_two,?_⟩
    intro p hp eq
    have f : linePoint s t p.1 ∈ frontier B := eq ▸ hp
    rcases frontier_bound sp hx f with he|he <;> simp [eq.trans (congrArg (linePoint s t) he)]
  obtain ⟨F,hF,f⟩ := bound m k line₁
  obtain ⟨G,hG,g⟩ := bound n h line₂
  have sub : hits ⊆ F ∪ G := by
    intro p hp
    obtain ⟨front,lines⟩ := meet p hp
    exact Finset.mem_union.mpr (lines.imp (f p front) (g p front))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hF hG))

end DCH.Merger
