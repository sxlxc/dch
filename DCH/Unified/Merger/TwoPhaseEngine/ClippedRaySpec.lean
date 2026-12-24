module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedCutRoof
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayMatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {back : Bool}
  {d : Line} {c : PointCertificate S T H}

theorem spans_discretize {x : ℝ} :
    Spans (UpperChain (discretize T H)) x ↔ Spans (UpperChain T) x := by
  constructor
  · intro sp
    have m : (x, roof (UpperChain (discretize T H)) x) ∈ upperClosure (discretize T H) :=
      closure_iff_roof.mpr ⟨sp, le_rfl⟩
    exact (closure_iff_roof.mp (mem_clippedRegion.mp (discretize_exact (T := T) (H := H) ▸ m)).1).1
  · intro sp
    let S' : Finset ℝ := insert (roof (UpperChain T) x) (H.image fun sc => sc.height x)
    let y : ℝ := S'.min' (Finset.insert_nonempty _ _)
    have mem : (x, y) ∈ upperClosure (discretize T H) := by
      rw [discretize_exact, mem_clippedRegion]
      exact ⟨closure_iff_roof.mpr ⟨sp, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩,
        fun sc ms => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ms))⟩
    exact (closure_iff_roof.mp mem).1

theorem ray_pt_eq (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (org : (endpoint back d.a d.b).eval τ = c.origin) (t : ℝ) :
    let x := if back then c.origin.1 - t else c.origin.1 + t
    (if back then c.rays.leftPoint t else c.rays.rightPoint t) =
      (x, lineYAt (d.a.eval τ) (d.b.eval τ) x) := by
  cases back
  · change d.b.eval τ = c.origin at org; rw [org] at edge ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, VertexRays.rightPoint, c.rays.left_of_adjacent edge,
      lineYAt, edgeSlope]; ext <;> [rfl; (field_simp [(sub_pos.mpr edge.2.2.1).ne']; ring)]
  · change d.a.eval τ = c.origin at org; rw [org] at edge ⊢
    simp only [↓reduceIte, VertexRays.leftPoint, c.rays.right_of_adjacent edge, lineYAt, edgeSlope]
    ext <;> [rfl; ring]

theorem ray_exit_spec (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (org : (endpoint back d.a d.b).eval τ = c.origin) :
    let z := if back then c.left else c.right
    (if back then z.1 < c.origin.1 else c.origin.1 < z.1) ∧
    (∀ x, (if back then x ≤ c.origin.1 else c.origin.1 ≤ x) →
      ((x, lineYAt (d.a.eval τ) (d.b.eval τ) x) ∈ clippedRegion (upperClosure T) H ↔
        (if back then z.1 ≤ x else x ≤ z.1))) ∧
    (∀ x, (if back then z.1 < x ∧ x ≤ c.origin.1 else c.origin.1 ≤ x ∧ x < z.1) →
      (x, lineYAt (d.a.eval τ) (d.b.eval τ) x) ∈ interior (clippedRegion (upperClosure T) H)) := by
  obtain ⟨a, ha, b, hb, hl, hlf, hr, hrf⟩ := c.rays.exits c.inside
  obtain rfl := (hlf _ c.leftPos.le).mp c.leftExit; obtain rfl := (hrf _ c.rightPos.le).mp c.rightExit
  have hconv := convex_clippedRegion (convex_upperClosure T) H
  have hcl : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have hmemZ : (if back then c.left else c.right) ∈ clippedRegion (upperClosure T) H := by
    cases back <;> [exact hcl.frontier_subset c.rightExit; exact hcl.frontier_subset c.leftExit]
  have hTpos : 0 < (if back then c.leftTime else c.rightTime) := by cases back <;> [exact hb; exact ha]
  have hzx : (if back then c.left else c.right).1 = if back then c.origin.1 - c.leftTime else c.origin.1 + c.rightTime := by
    have := congrArg Prod.fst (ray_pt_eq (back := back) edge org (if back then c.leftTime else c.rightTime))
    cases back <;> simpa [PointCertificate.left, PointCertificate.right] using this
  refine ⟨by cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hzx ⊢ <;> linarith, ?_, ?_⟩
  · intro x hx
    let t := if back then c.origin.1 - x else x - c.origin.1
    have ht : 0 ≤ t := by cases back <;> simp only [t, ↓reduceIte, Bool.false_eq_true] at hx ⊢ <;> linarith
    have heq := ray_pt_eq (back := back) edge org t
    have hpx : (if back then c.origin.1 - t else c.origin.1 + t) = x := by
      cases back <;> simp only [t, ↓reduceIte, Bool.false_eq_true] <;> ring
    rw [hpx] at heq; rw [← heq]
    cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hzx ⊢
    · rw [hr t ht]; constructor <;> intro h <;> linarith [show t = x - c.origin.1 from rfl]
    · rw [hl t ht]; constructor <;> intro h <;> linarith [show t = c.origin.1 - x from rfl]
  · intro x hx
    let T_e := if back then c.leftTime else c.rightTime; let t := if back then c.origin.1 - x else x - c.origin.1
    have ht0 : 0 ≤ t := by cases back <;> simp only [t, ↓reduceIte, Bool.false_eq_true] at hx ⊢ <;> linarith
    have htT : t < T_e := by cases back <;> simp only [t, T_e, ↓reduceIte, Bool.false_eq_true] at hx hzx ⊢ <;> linarith
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp c.inside)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨(1 - t / T_e) * ε, mul_pos (by rw [sub_pos, div_lt_one hTpos]; exact htT) hε, ?_⟩
    intro w hw; let r := 1 - t / T_e
    have hr0 : 0 < r := sub_pos.mpr ((div_lt_one hTpos).mpr htT)
    have h1r : 0 ≤ 1 - r := by simp only [r, sub_sub_cancel]; exact div_nonneg ht0 hTpos.le
    let p : Point := (x, lineYAt (d.a.eval τ) (d.b.eval τ) x)
    have horg : c.origin.2 = lineYAt (d.a.eval τ) (d.b.eval τ) c.origin.1 := by
      cases back <;> [change d.b.eval τ = c.origin at org; change d.a.eval τ = c.origin at org] <;>
      [rw [← org, lineYAt]; rw [← org, lineYAt]] <;> [field_simp [(sub_pos.mpr edge.2.2.1).ne']; skip] <;> ring
    have hp : p = r • c.origin + (1 - r) • (if back then c.left else c.right) := by
      have hz2 := exit_height (hi := back) edge org
      ext <;> simp only [p, r, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hzx, hz2, horg, lineYAt]
      · cases back <;> simp only [t, T_e, ↓reduceIte, Bool.false_eq_true] at hTpos ⊢ <;> field_simp [hTpos.ne'] <;> ring
      · cases back <;> simp only [t, T_e, ↓reduceIte, Bool.false_eq_true] at hTpos ⊢ <;>
          field_simp [hTpos.ne', (sub_pos.mpr edge.2.2.1).ne'] <;> ring
    let q : Point := c.origin + r⁻¹ • (w - p)
    have hq : q ∈ Metric.ball c.origin ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have : q - c.origin = r⁻¹ • (w - p) := by simp [q]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]; exact (inv_mul_lt_iff₀ hr0).mpr hw
    have hw_eq : w = r • q + (1 - r) • (if back then c.left else c.right) := by
      simp only [q, smul_add, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; rw [add_right_comm, ← hp]; abel
    rw [hw_eq]; exact hconv (hball hq) hmemZ hr0.le h1r (by ring)

theorem origin_above (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (org : (endpoint back d.a d.b).eval τ = c.origin) :
    lineYAt (d.a.eval τ) (d.b.eval τ) c.origin.1 < roof (UpperChain (discretize T H)) c.origin.1 := by
  have hi := c.inside; rw [← discretize_exact, interior_iff_roof] at hi
  have horg : c.origin.2 = lineYAt (d.a.eval τ) (d.b.eval τ) c.origin.1 := by
    cases back <;> [change d.b.eval τ = c.origin at org; change d.a.eval τ = c.origin at org] <;>
    [rw [← org, lineYAt]; rw [← org, lineYAt]] <;> [field_simp [(sub_pos.mpr edge.2.2.1).ne']; skip] <;> ring
  rw [← horg]; exact hi.2

end DCH.Unified.Merger.TwoPhaseEngine.Wing
