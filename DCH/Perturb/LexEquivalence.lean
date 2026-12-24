module

public import DCH.Perturb.LexTransport
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The inverse relabeling of even an arbitrary, infinite coordinate
decoder can be defined pointwise: the column interpolation is onto. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.LexTransport
open Filter
open scoped Topology Classical

theorem continuous_interpolate (v : Point→Point) (c : ℝ) (xs : List Point) :
    Continuous (fun x => interpolate v c x xs) := by
  induction xs with
  | nil => exact continuous_id.sub continuous_const
  | cons p xs ih =>
    by_cases h : p.1=c
    · simp only [interpolate,h,ite_true]
      exact (continuous_const.add (((continuous_id.sub continuous_const).div_const 2).min
        (continuous_const.mul (continuous_id.sub continuous_const)))).max ih
    · simpa only [interpolate,h,ite_false] using ih

theorem bottom_interpolate (v : Point→Point) (c : ℝ) (xs : List Point) :
    Tendsto (fun x => interpolate v c x xs) atBot atBot := by
  induction xs with
  | nil => apply Filter.tendsto_atBot.mpr; intro z
           filter_upwards [Filter.eventually_le_atBot (z+1)] with x h
           change x-1≤z;linarith
  | cons p xs ih =>
    by_cases h : p.1=c
    · simp only [interpolate,h,ite_true]
      apply Filter.tendsto_atBot.mpr; intro z
      filter_upwards [Filter.eventually_le_atBot ((v p).2+(z-p.2)/2),Filter.tendsto_atBot.mp ih z] with x hx small
      exact max_le (by unfold cone; linarith [min_le_right ((x-(v p).2)/2) (2*(x-(v p).2))]) small
    · simpa only [interpolate,h,ite_false] using ih

theorem top_interpolate (v : Point→Point) (c : ℝ) (xs : List Point) :
    Tendsto (fun x => interpolate v c x xs) atTop atTop := by
  induction xs with
  | nil => apply Filter.tendsto_atTop.mpr; intro z
           filter_upwards [Filter.eventually_ge_atTop (z+1)] with x h
           change z≤x-1;linarith
  | cons p xs ih =>
    by_cases h : p.1=c
    · simp only [interpolate,h,ite_true]
      exact tendsto_atTop_mono (fun _ => le_max_right ..) ih
    · simpa only [interpolate,h,ite_false] using ih

def equivalence (v : Point→Point) (xs : List Point) : Columns.Dictionary.Key ≃o Columns.Dictionary.Key :=
  OrderIso.ofSurjective (embedding v xs) (by
    intro k
    obtain ⟨x,hx⟩ := (continuous_interpolate v (ofLex k).1 xs).surjective
      (top_interpolate v _ xs) (bottom_interpolate v _ xs) (ofLex k).2
    change interpolate v (ofLex k).1 x xs=(ofLex k).2 at hx
    exact ⟨toLex ((ofLex k).1,x),by change toLex ((ofLex k).1,interpolate v (ofLex k).1 x xs)=k; rw [hx];rfl⟩)

end DCH.Perturb.LexTransport
