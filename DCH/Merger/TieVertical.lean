module

public import DCH.Merger.TieMark
import Mathlib.Tactic

/-! The quadratic displacement makes each nonpositive turn at distinct columns strictly negative. The smaller cubic displacement distinguishes coincident copies. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

def up (u : ℝ) (a : Mark) : Point := (a.x,a.y+u^2*(a.x^2+u*a.score))

theorem pos_parameter : ∀ᶠ u in PositiveLimit,0<u := eventually_mem_nhdsWithin

theorem small_parameter : Tendsto (fun u : ℝ => u) PositiveLimit (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem up_limit (a : Mark) : Tendsto (fun u => (up u a).2) PositiveLimit (𝓝 a.y) := by
  simpa [up] using tendsto_const_nhds (x:=a.y) |>.add
    ((small_parameter.pow 2).mul (tendsto_const_nhds (x:=a.x^2) |>.add
      (small_parameter.mul_const a.score)))

def Better (a b : Mark) := a.y<b.y ∨ a.pt=b.pt ∧ a.score<b.score

theorem higher (h : Better a b) : ∀ᶠ u in PositiveLimit,(up u a).2<(up u b).2 := by
  rcases h with lt|⟨eq,lt⟩
  · exact (up_limit a).eventually_lt (up_limit b) lt
  have x : a.x=b.x := congrArg Prod.fst eq
  have y : a.y=b.y := congrArg Prod.snd eq
  filter_upwards [pos_parameter] with u hu
  simp only [up,x,y]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_left lt hu) _) (sq_pos_of_pos hu)) _

private def changeOfTurn (u : ℝ) (l a r : Mark) :=
  -(r.x-l.x)*(a.x-l.x)*(r.x-a.x)+u*((a.score-l.score)*(r.x-a.x)-(r.score-a.score)*(a.x-l.x))

private theorem turn_eq (u : ℝ) (l a r : Mark) :
    margin (up u l) (up u a) (up u r)=margin l.pt a.pt r.pt+u^2*changeOfTurn u l a r := by
  simp only [up,margin,changeOfTurn,Mark.x,Mark.y]
  ring

theorem turn_limit (l a r : Mark) :
    Tendsto (fun u => margin (up u l) (up u a) (up u r)) PositiveLimit
      (𝓝 (margin l.pt a.pt r.pt)) := by
  simp only [turn_eq]
  have ct : Continuous (fun u => margin l.pt a.pt r.pt+u^2*changeOfTurn u l a r) := by
    unfold changeOfTurn
    fun_prop
  simpa only [Function.comp_def,zero_pow (by decide : 2≠0),zero_mul,add_zero] using ct.continuousAt.tendsto.comp small_parameter

theorem falling (left : l.x<a.x) (right : a.x<r.x) (bad : margin l.pt a.pt r.pt≤0) :
    ∀ᶠ u in PositiveLimit,margin (up u l) (up u a) (up u r)<0 := by
  have ct : Continuous (fun u => changeOfTurn u l a r) := by
    unfold changeOfTurn
    fun_prop
  have neg : changeOfTurn 0 l a r<0 := by
    simp only [changeOfTurn,zero_mul,add_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr (left.trans right)))
      (sub_pos.mpr left)) (sub_pos.mpr right)
  filter_upwards [(ct.continuousAt.tendsto.comp small_parameter).eventually_lt_const neg,
    pos_parameter] with u h hu
  rw [turn_eq]
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sq_pos_of_pos hu) h)).trans_le bad

end DCH.Merger.Tie
