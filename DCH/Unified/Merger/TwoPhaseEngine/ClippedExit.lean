module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedRaySpec
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {back : Bool}
  {d : Line} {c : PointCertificate S T H}

theorem exit_past (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (org : (endpoint back d.a d.b).eval τ = c.origin) {x : ℝ}
    (side : if back then x < c.origin.1 else c.origin.1 < x) (inner : InnerSpan (UpperChain T) x)
    (above : lineYAt (d.a.eval τ) (d.b.eval τ) x < roof (UpperChain (discretize T H)) x) :
    x ∈ Ioo c.left.1 c.right.1 := by
  obtain ⟨_, hmem, _⟩ := ray_exit_spec (back := back) edge org
  have hL : c.left.1 ≤ c.origin.1 := by
    cases e : c.rays.toRight <;> simp [PointCertificate.left, VertexRays.leftPoint, e]; linarith [c.leftPos]
  have hR : c.origin.1 ≤ c.right.1 := by
    cases e : c.rays.toLeft <;> simp [PointCertificate.right, VertexRays.rightPoint, e]; linarith [c.rightPos]
  have hpt : (x, lineYAt (d.a.eval τ) (d.b.eval τ) x) ∈ interior (clippedRegion (upperClosure T) H) := by
    rw [← discretize_exact, interior_iff_roof, discretize_innerSpan]; exact ⟨inner, above⟩
  have hside : if back then x ≤ c.origin.1 else c.origin.1 ≤ x := by
    cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at side ⊢ <;> linarith
  have hm := (hmem x hside).mp (interior_subset hpt)
  have hne : (x, lineYAt (d.a.eval τ) (d.b.eval τ) x) ≠ (if back then c.left else c.right) := by
    intro eq; rw [eq] at hpt; cases back <;> [exact c.rightExit.2 hpt; exact c.leftExit.2 hpt]
  have hnx : x ≠ (if back then c.left else c.right).1 := fun ex => hne (Prod.ext ex (by rw [ex, ← exit_height edge org]))
  cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at side hm hnx ⊢
  · exact ⟨hL.trans_lt side, lt_of_le_of_ne hm hnx⟩
  · exact ⟨lt_of_le_of_ne hm (Ne.symm hnx), side.trans_le hR⟩

theorem exit_wall (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (org : (endpoint back d.a d.b).eval τ = c.origin) {w : Loc}
    (ext : ∀ z ∈ UpperChain T, if back then (w.eval τ).1 ≤ z.1 else z.1 ≤ (w.eval τ).1)
    (side : if back then (w.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (w.eval τ).1)
    (sp : Spans (UpperChain T) (w.eval τ).1)
    (above : lineYAt (d.a.eval τ) (d.b.eval τ) (w.eval τ).1 ≤ roof (UpperChain (discretize T H)) (w.eval τ).1) :
    Scan.Contact τ (if back then c.left else c.right) w none d := by
  obtain ⟨_, hmem, _⟩ := ray_exit_spec edge org
  have hcl : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have hzM : (if back then c.left else c.right) ∈ clippedRegion (upperClosure T) H := by
    cases back <;> [exact hcl.frontier_subset c.rightExit; exact hcl.frontier_subset c.leftExit]
  have hzSp : Spans (UpperChain T) (if back then c.left else c.right).1 :=
    spans_discretize.mp (closure_iff_roof.mp (discretize_exact (T := T) (H := H) ▸ hzM)).1
  have hm := (hmem _ side).mp (by rw [← discretize_exact, closure_iff_roof]; exact ⟨spans_discretize.mpr sp, above⟩)
  change (if back then c.left else c.right).1 = (w.eval τ).1
  cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at ext hm hzSp ⊢
  · obtain ⟨_, ⟨b, mb, hzb⟩⟩ := hzSp; exact le_antisymm (hzb.trans (ext b mb)) hm
  · obtain ⟨⟨a, ma, haz⟩, _⟩ := hzSp; exact le_antisymm hm ((ext a ma).trans haz)

theorem exit_segment (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (org : (endpoint back d.a d.b).eval τ = c.origin)
    {p q : ℝ} (hpq : p < q) (spP : Spans (UpperChain T) p) (spQ : Spans (UpperChain T) q)
    (side : if back then q ≤ c.origin.1 else c.origin.1 ≤ p)
    {u v : Loc} (huv : (u.eval τ).1 < (v.eval τ).1)
    (hR : ∀ x ∈ Icc p q, roof (UpperChain (discretize T H)) x = lineYAt (u.eval τ) (v.eval τ) x)
    (hsign : if back then roof (UpperChain (discretize T H)) p ≤ lineYAt (d.a.eval τ) (d.b.eval τ) p ∧
                          lineYAt (d.a.eval τ) (d.b.eval τ) q < roof (UpperChain (discretize T H)) q
             else lineYAt (d.a.eval τ) (d.b.eval τ) p < roof (UpperChain (discretize T H)) p ∧
                  roof (UpperChain (discretize T H)) q ≤ lineYAt (d.a.eval τ) (d.b.eval τ) q) :
    Scan.Contact τ (if back then c.left else c.right) u (some v) d := by
  obtain ⟨hltO, hmem, hint⟩ := ray_exit_spec edge org; set z := if back then c.left else c.right
  have hcl : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have hzM : z ∈ clippedRegion (upperClosure T) H := by cases back <;> [exact hcl.frontier_subset c.rightExit; exact hcl.frontier_subset c.leftExit]
  have hzL : z.2 = lineYAt (d.a.eval τ) (d.b.eval τ) z.1 := exit_height edge org
  have hzR_le : z.2 ≤ roof (UpperChain (discretize T H)) z.1 := (closure_iff_roof.mp (discretize_exact (T := T) (H := H) ▸ hzM)).2
  have hIcc : z.1 ∈ Icc p q := by
    cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at side hsign ⊢
    · refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
      · have := (hmem p side).mp (by rw [← discretize_exact, closure_iff_roof]; exact ⟨spans_discretize.mpr spP, hsign.1.le⟩)
        simp only [Bool.false_eq_true, ↓reduceIte] at this; linarith
      · have hi := hint q ⟨side.trans hpq.le, lt_of_not_ge h⟩; rw [← discretize_exact, interior_iff_roof] at hi; linarith [hi.2]
    · refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
      · have hi := hint p ⟨lt_of_not_ge h, hpq.le.trans side⟩; rw [← discretize_exact, interior_iff_roof] at hi; linarith [hi.2]
      · have := (hmem q side).mp (by rw [← discretize_exact, closure_iff_roof]; exact ⟨spans_discretize.mpr spQ, hsign.2.le⟩)
        simp only [↓reduceIte] at this; linarith
  have hOrgIn : InnerSpan (UpperChain T) c.origin.1 := by
    have hi := c.inside; rw [← discretize_exact, interior_iff_roof, discretize_innerSpan] at hi; exact hi.1
  have hzEq : z.2 = roof (UpperChain (discretize T H)) z.1 := by
    by_contra hne; have hlt : z.2 < roof (UpperChain (discretize T H)) z.1 := lt_of_le_of_ne hzR_le hne
    have hnot : ¬ InnerSpan (UpperChain T) z.1 := fun hi => by
      have hni : z ∉ interior (clippedRegion (upperClosure T) H) := by cases back <;> [exact c.rightExit.2; exact c.leftExit.2]
      rw [← discretize_exact, interior_iff_roof, discretize_innerSpan] at hni; exact hni ⟨hi, hlt⟩
    obtain ⟨⟨a0, ma0, ha0⟩, ⟨b0, mb0, hb0⟩⟩ := hOrgIn; obtain ⟨⟨a', ma', ha'⟩, _⟩ := spP; obtain ⟨_, ⟨b', mb', hb'⟩⟩ := spQ
    cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hltO side hsign
    · by_cases hq : z.1 = q; · rw [hq] at hzL hlt; linarith
      · exact hnot ⟨⟨a0, ma0, ha0.trans hltO⟩, ⟨b', mb', (lt_of_le_of_ne hIcc.2 hq).trans_le hb'⟩⟩
    · by_cases hp : z.1 = p; · rw [hp] at hzL hlt; linarith
      · exact hnot ⟨⟨a', ma', ha'.trans_lt (lt_of_le_of_ne hIcc.1 (Ne.symm hp))⟩, ⟨b0, mb0, hltO.trans hb0⟩⟩
  have hzUV : z.2 = lineYAt (u.eval τ) (v.eval τ) z.1 := hzEq.trans (hR z.1 hIcc)
  refine ⟨by simp only [orientReal, hzUV, lineYAt]; field_simp [(sub_pos.mpr huv).ne']; ring, fun heq => ?_⟩
  have hconst : lineYAt (u.eval τ) (v.eval τ) q - lineYAt (d.a.eval τ) (d.b.eval τ) q =
      lineYAt (u.eval τ) (v.eval τ) p - lineYAt (d.a.eval τ) (d.b.eval τ) p := by
    simp only [orientReal] at heq; simp only [lineYAt]; field_simp [(sub_pos.mpr huv).ne', (sub_pos.mpr edge.2.2.1).ne']
    linear_combination -(q - p) * heq
  rw [← hR p ⟨le_rfl, hpq.le⟩, ← hR q ⟨hpq.le, le_rfl⟩] at hconst
  cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hsign <;> linarith

end DCH.Unified.Merger.TwoPhaseEngine.Wing
