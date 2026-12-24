module

public import DCH.Merger.SpliceClipArray
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! Strict vertices of convex regions are determined in arbitrarily
small open neighborhoods. Thus every clipped vertex off the edit
keeps its exact old coordinate, even if an incident unbounded or
vertical face is present. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Filter AffineMap
open scoped Topology

theorem convex_local_extreme {A B W : Set Point} {p : Point} (cB : Convex ℝ B) (open_ : IsOpen W) (here : p∈W)
    (agree : ∀ q∈W, q∈A ↔ q∈B) (extreme : p∈A.extremePoints ℝ) : p∈B.extremePoints ℝ := by
  have member := (agree p here).mp extreme.1
  refine ⟨member,?_⟩
  intro x hx y hy seg
  have near (q : Point) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), homothety p t q∈W := by
    have cont : Continuous (fun t : ℝ => homothety p t q) := lineMap_continuous
    have tend := cont.tendsto' 0 p (by simp)
    exact ((tend.eventually (open_.eventually_mem here))).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t∈Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,xt,yt,rng⟩ := ((near x).and ((near y).and positive)).exists
  let f := homothety p t
  have inA (z : Point) (hz : z∈B) (win : f z∈W) : f z∈A :=
    (agree _ win).mpr (cB.segment_subset member hz (lineMap_mem_segment ℝ p z ⟨rng.1.le,rng.2.le⟩))
  have line : p∈openSegment ℝ (f x) (f y) := by
    rw [←image_openSegment ℝ f x y]; exact ⟨p,seg,homothety_apply_same p t⟩
  have eq := extreme.2 (inA x hx xt) (inA y hy yt) line
  exact homothety_injective p rng.1.ne' (eq.trans (homothety_apply_same p t).symm)

theorem Valid.outside_vertex {T U : Finset Point} {v : SpliceView} (hv : v.Valid T U) (H : Finset Shortcut)
    {p : Point} (off : v.Outside p.1) : p∈ClippedChain T H ↔ p∈ClippedChain U H := by
  have same (z : Point) (hz : z∈{w : Point | v.Outside w.1}) := (hv.outside_clipped H hz).1
  exact ⟨convex_local_extreme (convex_clippedRegion (convex_upperClosure U) H) v.outside_open off same,
    convex_local_extreme (convex_clippedRegion (convex_upperClosure T) H) v.outside_open off (fun z hz => (same z hz).symm)⟩

end DCH.Merger.SpliceView
