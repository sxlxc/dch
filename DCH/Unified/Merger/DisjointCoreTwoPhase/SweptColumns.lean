module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DirectRay
public import DCH.Merger.VisitedColumns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open DCH.Merger DisjointCore PerturbCmp DisjointCoreCreate.Anchors SymbolicApply
open DisjointCoreTwoPhase.Scan Overlay
open scoped Classical

namespace Direct
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
    {d : Line} {back b : Bool} {τ : Params} {v : Loc} {x : Data}

theorem positive_column (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (origin : (endpoint back d.a d.b).eval τ = c.origin)
    (sign : CorrectSign τ d v) (pos : side d v = true)
    (dir : ahead back c.origin (v.eval τ))
    (mem : v.eval τ ∈ clippedRegion (upperClosure T) G) :
    (v.eval τ).1 ∈ c.interval := by
  have above := (side_iff sign).mp pos
  unfold orientReal at above
  rw [← c.extent_eq]
  refine .inr ⟨c.inside,?_⟩
  cases back
  · change d.b.eval τ = c.origin at origin
    rw [origin] at edge above
    refine .inr ⟨(v.eval τ).1 - c.origin.1,sub_nonneg.mpr dir,?_,?_⟩
    · simp [VertexRays.rightPoint,c.rays.left_of_adjacent edge]
    apply clipped_below mem
    · simp [c.rays.left_of_adjacent edge]
    simp only [c.rays.left_of_adjacent edge,edgeSlope]
    rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr edge.2.2.1)]
    nlinarith
  change d.a.eval τ = c.origin at origin
  rw [origin] at edge above
  refine .inl ⟨c.origin.1 - (v.eval τ).1,sub_nonneg.mpr dir,?_,?_⟩
  · simp [VertexRays.leftPoint,c.rays.right_of_adjacent edge]
  apply clipped_below mem
  · simp [c.rays.right_of_adjacent edge]
  simp only [c.rays.right_of_adjacent edge,edgeSlope]
  rw [← mul_div_assoc,sub_le_comm,le_div_iff₀ (sub_pos.mpr edge.2.2.1)]
  nlinarith

private theorem tests_le (xs : List Loc) (f : Loc → Loc) (lo hi : ℝ)
    (pass : ∀ w ∈ xs, side d (f w) = true → (w.eval τ).1 ∈ Set.Icc lo hi) :
    (swept (rayLine d) (xs.map fun w => (f w).point)).length ≤
      ((xs.map fun w => (w.eval τ).1).filter fun u => decide (u ∈ Set.Icc lo hi)).length + 1 := by
  induction xs with
  | nil => simp [swept]
  | cons w xs ih =>
    by_cases p : side d (f w) = true
    · have m := pass w List.mem_cons_self p
      have sub := ih fun a h => pass a (.tail _ h)
      unfold side at p
      simpa only [List.map_cons,swept,p,ite_true,List.filter_cons,m,decide_true,List.length_cons] using Nat.succ_le_succ sub
    unfold side at p
    simp [swept,p]

/-- Charge each passing test to the column of its own locator, even
when many consecutive locators sample the same shortcut endpoint. -/
theorem swept_visited (vs : List Loc) (E : List Edge)
    (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (origin : (endpoint back d.a d.b).eval τ = c.origin)
    (cols : (vs.map fun w => (w.eval τ).1) = E.map (stopColumn back))
    (roof : ∀ w ∈ vs, let y := sample x b back w
      CorrectSign τ d y ∧ y.eval τ ∈ clippedRegion (upperClosure T) G ∧
      ahead back c.origin (w.eval τ) ∧ ahead back (w.eval τ) (y.eval τ)) :
    (swept (rayLine d) (samples x b back vs)).length ≤ counted back c.left.1 c.right.1 E + 1 := by
  let ys := if back then vs.reverse else vs
  have eq : samples x b back vs = ys.map fun w => (sample x b back w).point := by
    cases back <;> simp [samples,ys,points]
  have pass : ∀ w ∈ ys, side d (sample x b back w) = true →
      (w.eval τ).1 ∈ Set.Icc c.left.1 c.right.1 := by
    intro w m pos
    obtain ⟨sign,mem,a,q⟩ := roof w (by cases back <;> simpa [ys] using m)
    have dir : ahead back c.origin ((sample x b back w).eval τ) := by
      cases back
      · exact le_trans a q
      exact le_trans q a
    have h := positive_column edge origin sign pos dir mem
    cases back
    · exact ⟨c.origin_mem.1.trans a,le_trans q h.2⟩
    exact ⟨h.1.trans q,le_trans a c.origin_mem.2⟩
  rw [eq]
  have le := tests_le ys (sample x b back) _ _ pass
  have same : ((ys.map fun w => (w.eval τ).1).filter fun u =>
      decide (u ∈ Set.Icc c.left.1 c.right.1)).length = counted back c.left.1 c.right.1 E := by
    cases back <;> simp only [ys,Bool.false_eq_true,ite_false,ite_true,List.map_reverse,
      List.filter_reverse,List.length_reverse,cols,List.filter_map,List.length_map,counted,Function.comp_def]
  rwa [same] at le

end Direct
end DCH.Unified.Merger.DisjointCoreTwoPhase
