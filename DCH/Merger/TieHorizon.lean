module

public import DCH.Merger.RimFrame
public import DCH.Perturb.FixedWeight
import Mathlib.Tactic

/-! The eight auxiliary endpoints are given by nine common large parameters. Their abscissas are separated by constant offsets and their heights decrease in order of installation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


open Rim Perturb.Fixed

abbrev Pair := ℝ × ℝ
abbrev Horizon := ℝ × Pair × Pair × Pair × Pair

def high : Filter Pair := atTop.curry atTop

def horizon : Filter Horizon := atTop.curry (high.curry (high.curry (high.curry high)))

instance horizon_neBot : horizon.NeBot := by unfold horizon high;infer_instance

def ends (x : ℝ) (y : Pair) : Ends := ⟨(-x,-y.1),(x,-y.2)⟩

def guards (w : Horizon) : Rim.Frame :=
  ⟨ends w.1 w.2.1,ends (w.1+1) w.2.2.1,ends (w.1+3) w.2.2.2.1,ends (w.1+2) w.2.2.2.2⟩

theorem fits (R : Finset Point) (x : ℝ) : ∀ᶠ y in high,(ends x y).Fit R := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [tendsto_neg_atTop_atBot.eventually (low R (-x))] with a ha
  filter_upwards [tendsto_neg_atTop_atBot.eventually (low (insert (-x,-a) R) x)] with b hb
  exact ⟨ha,hb⟩

theorem enclose {R : Finset Point} {x z : ℝ} {a : Pair}
    (inner : (ends x a).Around R) (lt : x<z) (b : Pair) :
    (ends z b).Around ((ends x a).add R) := by
  have width : -x<x := inner.width
  refine ⟨show -z<z by linarith,?_,?_⟩
  · intro p m
    change -z<p.1
    rcases Ends.mem.mp m with rfl|rfl|h
    · change -z<x
      linarith
    · exact neg_lt_neg lt
    exact (neg_lt_neg lt).trans (inner.before p h)
  · intro p m
    change p.1<z
    rcases Ends.mem.mp m with rfl|rfl|h
    · exact lt
    · exact width.trans lt
    exact (inner.after p h).trans lt

theorem suitable (R : Finset Point) : ∀ᶠ w in horizon,(guards w).Suitable R := by
  have l : ∀ᶠ x in atTop,∀p∈R,-x<p.1 :=
    (eventually_all_finset _).mpr (fun _ _ => tendsto_neg_atTop_atBot.eventually (eventually_lt_atBot _))
  have r : ∀ᶠ x in atTop,∀p∈R,p.1<x :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_gt_atTop _)
  refine eventually_curry_iff.mpr ?_
  filter_upwards [l,r,eventually_gt_atTop (0:ℝ)] with x lo hi pos
  refine eventually_curry_iff.mpr ?_
  filter_upwards [fits R x] with a ha
  have ia : (ends x a).Around R := ⟨show -x<x by linarith,lo,hi⟩
  refine eventually_curry_iff.mpr ?_
  filter_upwards [fits ((ends x a).add R) (x+1)] with b hb
  have ib := enclose ia (show x<x+1 by linarith) b
  refine eventually_curry_iff.mpr ?_
  filter_upwards [fits ((ends (x+1) b).add ((ends x a).add R)) (x+3)] with c hc
  have ic := enclose ib (show x+1<x+3 by linarith) c
  filter_upwards [fits ((ends (x+3) c).add ((ends (x+1) b).add ((ends x a).add R))) (x+2)] with d hd
  have id := enclose ib (show x+1<x+2 by linarith) d
  have sep : x+2<x+3 := by linarith
  exact ⟨ia,ib,ic,⟨id,neg_lt_neg sep,sep⟩,ha,hb,hc,hd⟩

end DCH.Merger.Tie
