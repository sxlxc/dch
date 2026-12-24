module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAvoid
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

def slide (h : ℝ) (p : Point) : Point := (p.1+h,p.2)

theorem slope_slide (a b : Point) (h : ℝ) :
    edgeSlope (slide h a) (slide h b) = edgeSlope a b := by
  simp [slide,edgeSlope]

theorem zero_slide (a b : Point) (h : ℝ) :
    edgeHeight (slide h a) (slide h b) 0 = edgeHeight a b 0 - h * edgeSlope a b := by
  rw [edgeHeight,slope_slide,edgeHeight]
  simp only [slide]
  ring

theorem same_x {a b c d : ℝ} (ab : a < b) (cd : c < d) (s : a+b = c+d)
    (p : a*b = c*d) : a = c ∧ b = d := by
  have eq : (a-c)*(a-d) = 0 := by linear_combination a*s - p
  rcases mul_eq_zero.mp eq with h|h <;> constructor <;> linarith

private theorem unique (a b c d : Point) (ab : a.1 < b.1)
    (cd : c.1 < d.1) (eq : a.1+b.1 = c.1+d.1) (pr : c.1*d.1 = a.1*b.1)
    (m : edgeSlope a b = edgeSlope c d) (i : edgeHeight a b 0 = edgeHeight c d 0) :
    a = c ∧ b = d := by
  obtain ⟨x,y⟩ := same_x ab cd eq pr.symm
  have left : a.2 = c.2 := by
    rw [edgeHeight,edgeHeight,x,m] at i
    exact add_right_cancel i
  rw [edgeSlope,edgeSlope,x,y,left] at m
  have right := (div_left_inj' (sub_pos.mpr cd).ne').mp m
  exact ⟨Prod.ext x left,Prod.ext y (sub_left_inj.mp right)⟩

theorem generic (a b c d p q : Point) (side : Bool) :
    ∀ᶠ v in PositiveLimit,
      let h := if side then v else 0
      let k := if !side then v else 0
      a.1 < b.1 → c.1 < d.1 → (a = c ∧ b = d) ∨
        Escapes (slide h a) (slide h b) (slide h c) (slide h d) (slide k p) (slide k q) := by
  by_cases coeff : a.1+b.1 - (c.1+d.1) ≠ 0 ∨ c.1*d.1-a.1*b.1 ≠ 0
  · filter_upwards [translate_near a.1 b.1 p.1 q.1 _ _ side coeff] with v good
    dsimp only at good ⊢
    intro _ _
    right
    unfold Escapes
    dsimp only [slide]
    right
    intro eq
    apply good
    unfold det at eq ⊢
    linear_combination eq
  push Not at coeff
  obtain ⟨sum,prod⟩ := coeff
  by_cases base : edgeSlope a b - edgeSlope c d ≠ 0 ∨
      edgeHeight a b 0 - edgeHeight c d 0 ≠ 0
  · filter_upwards [translate_near a.1 b.1 p.1 q.1 _ _ side base] with v good
    dsimp only at good ⊢
    intro ab cd
    obtain ⟨l,r⟩ := same_x ab cd (sub_eq_zero.mp sum) (sub_eq_zero.mp prod).symm
    right
    unfold Escapes
    dsimp only
    left
    rw [slope_slide,slope_slide,slope_slide,zero_slide,zero_slide,zero_slide]
    simp only [slide,l,r,sub_self] at good ⊢
    intro eq
    apply good
    unfold det at eq ⊢
    linear_combination eq
  push Not at base
  filter_upwards with v
  dsimp only
  intro ab cd
  exact .inl (unique a b c d ab cd (sub_eq_zero.mp sum) (sub_eq_zero.mp prod)
    (sub_eq_zero.mp base.1) (sub_eq_zero.mp base.2))

end Columns

end DCH.Unified.Merger.PhysMergerFinal.Finish
