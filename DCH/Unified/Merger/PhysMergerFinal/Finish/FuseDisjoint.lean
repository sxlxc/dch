module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeparation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open DCH.Merger PerturbCmp Filter
open scoped Classical
namespace Columns
open Perturb Perturb.Fixed
open scoped Polynomial
set_option maxHeartbeats 1700000

private theorem final_shift (a b c d p q : Point) (e : Bool) :
    ∀ᶠ v in PositiveLimit, ∀ w : Weights, ∀ᶠ η in PositiveLimit,
      let h := if e then v else 0
      let k := if !e then v else 0
      let F := move w η
      (F (slide h a)).1 < (F (slide h b)).1 → (F (slide h c)).1 < (F (slide h d)).1 →
      (F (slide k p)).1 < (F (slide k q)).1 → ∀ r : ℝ,
      edgeHeight (F (slide h a)) (F (slide h b)) r = edgeHeight (F (slide h c)) (F (slide h d)) r →
      edgeHeight (F (slide h a)) (F (slide h b)) r = edgeHeight (F (slide k p)) (F (slide k q)) r →
      ∀ t : ℝ, edgeHeight (F (slide h a)) (F (slide h b)) t =
        edgeHeight (F (slide h c)) (F (slide h d)) t := by
  filter_upwards [generic a b c d p q e] with v gen w
  dsimp only at gen
  by_cases ab : a.1 < b.1
  · by_cases cd : c.1 < d.1
    · rcases gen ab cd with ⟨rfl,rfl⟩|esc
      · filter_upwards with η
        dsimp only;intros;rfl
      filter_upwards [avoid esc w] with η avoid_
      dsimp only
      intro first second third r eq eq'
      exact (avoid_ first second third r eq eq').elim
    filter_upwards with η
    dsimp only
    intro _ bad
    exact (cd (lt_of_add_lt_add_right bad)).elim
  filter_upwards with η
  dsimp only
  intro bad
  exact (ab (lt_of_add_lt_add_right bad)).elim

theorem disjoint (a b c d p q : TaggedPoint) {e : Bool} (ha : side a = e) (hb : side b = e)
    (hc : side c = e) (hd : side d = e) (hp : side p = !e) (hq : side q = !e) :
    ∀ᶠ τ in levels, (a.eval τ).1 < (b.eval τ).1 → (c.eval τ).1 < (d.eval τ).1 →
      (p.eval τ).1 < (q.eval τ).1 → ∀ r : ℝ,
      edgeHeight (a.eval τ) (b.eval τ) r = edgeHeight (c.eval τ) (d.eval τ) r →
      edgeHeight (a.eval τ) (b.eval τ) r = edgeHeight (p.eval τ) (q.eval τ) r →
      ∀ t : ℝ, edgeHeight (a.eval τ) (b.eval τ) t = edgeHeight (c.eval τ) (d.eval τ) t := by
  unfold levels Tie.dust
  apply eventually_curry_iff.mpr
  filter_upwards with h
  apply eventually_curry_iff.mpr
  filter_upwards with u
  apply eventually_curry_iff.mpr
  filter_upwards [final_shift (Tie.up u (mark h a)) (Tie.up u (mark h b))
      (Tie.up u (mark h c)) (Tie.up u (mark h d)) (Tie.up u (mark h p))
      (Tie.up u (mark h q)) e] with v sep
  apply eventually_curry_iff.mpr
  filter_upwards with w
  simp only [evaluate,Tie.image,Tie.shift,marked,ha,hb,hc,hd,hp,hq]
  exact sep w

end Columns

end DCH.Unified.Merger.PhysMergerFinal.Finish
