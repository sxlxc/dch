module

public import DCH.Merger.TieBracket
public import DCH.Perturb.FixedGeneric
import Mathlib.Tactic

/-! A fixed number of auxiliary parameters suffice to interpret arbitrary histories. The formula for one marked input uses its two coordinates and priority only. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


open Perturb.Fixed

abbrev Dust := ℝ × ℝ × Weights × ℝ

def dust : Filter Dust :=
  PositiveLimit.curry (PositiveLimit.curry ((small 6).curry PositiveLimit))

instance dust_neBot : dust.NeBot := by unfold dust;infer_instance

def image (t : Dust) (a : Mark) :=
  move t.2.2.1 t.2.2.2 (shift t.1 t.2.1 a)

theorem fixed (R : Finset Point) : ∀ᶠ t in dust,∃C : Coding R,C.send=Tie.image t := by
  unfold dust
  rw [eventually_curry_iff]
  filter_upwards [vertical (pool R)] with u hu
  rw [eventually_curry_iff]
  filter_upwards [horizontal hu] with v h
  let f := shift u v
  let W := (pool R).image f
  have regular : ∀ᶠ z in (small 6).curry PositiveLimit,∀B∈(pool R).powerset,Separate B →
      GeneralPosition (B.image (Tie.image (u,v,z))) := by
    refine (eventually_all_finset _).mpr fun B mb => ?_
    by_cases sep : Separate B
    · have sub := Finset.mem_powerset.mp mb
      apply eventually_curry_iff.mpr
      filter_upwards [avoids (h.columns sub sep)] with w good
      filter_upwards [good] with η gp _
      rw [Finset.image_image] at gp
      exact gp
    · simp [sep]
  rw [eventually_curry_iff] at regular ⊢
  filter_upwards [regular] with w reg
  have vanishes (p : Point) (_ : p∈W) :
      Tendsto (fun η => η*weight w p) PositiveLimit (𝓝 0) := by
    have smallη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using smallη.mul_const (weight w p)
  filter_upwards [reg,upperVertices_lift W (fun p t => t*weight w p) vanishes] with η gp vertices
  refine ⟨⟨Tie.image (u,v,w,η),?_,fun _ ma _ mb x => h.order _ ma _ mb x,?_,
    fun _ sub sep => gp _ (Finset.mem_powerset.mpr sub) sep⟩,rfl⟩
  · intro a ma b mb eq
    exact h.inj ma mb (vertices.1 (Finset.mem_image_of_mem f ma) (Finset.mem_image_of_mem f mb) eq)
  · intro B sub both a m
    have side := vertices.2 (B.image f) (Finset.image_subset_image sub) _ (Finset.mem_image_of_mem f m)
    rw [Finset.image_image] at side
    exact side.trans (h.reveal sub both m)

end DCH.Merger.Tie
