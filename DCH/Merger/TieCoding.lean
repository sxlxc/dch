module

public import DCH.Merger.TieBracket
import Mathlib.Tactic

/-! A final serial perturbation avoids all unforced incidences. One choice works for every admissible set of active records and for both versions of each left record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {tag : Point → ℕ}

def specialize (u v : ℝ) (tag : Point → ℕ) (z : ℝ) (a : Mark) :=
  lift (serialError tag) z (shift u v a)

theorem Horizontal.specialize (h : Horizontal (pool R) u v)
    (tags : Set.InjOn tag ((pool R).image (shift u v))) :
    ∀ᶠ z in PositiveLimit, ∃C : Coding R,C.send=Tie.specialize u v tag z := by
  let f := shift u v
  let W := (pool R).image f
  have regular : ∀ᶠ z in PositiveLimit,∀B∈(pool R).powerset,Separate B →
      GeneralPosition (B.image (Tie.specialize u v tag z)) := by
    refine (eventually_all_finset _).mpr fun B mb => ?_
    by_cases sep : Separate B
    · have sub := Finset.mem_powerset.mp mb
      have region : B.image f⊆W := Finset.image_subset_image sub
      filter_upwards [online_general_position (B.image f) tag (tags.mono region) (h.columns sub sep)]
        with z good _
      have gp := (good _ (Finset.Subset.refl _)).1
      rw [Finset.image_image] at gp
      exact gp
    · simp [sep]
  filter_upwards [regular,upperVertices_lift W (serialError tag)
      (fun p _ => serialError_tendsto tag p)] with z gp vertices
  refine ⟨⟨Tie.specialize u v tag z,?_,fun _ ma _ mb x => h.order _ ma _ mb x,?_,
    fun _ sub sep => gp _ (Finset.mem_powerset.mpr sub) sep⟩,rfl⟩
  · intro a ma b mb eq
    exact h.inj ma mb (vertices.1 (Finset.mem_image_of_mem f ma) (Finset.mem_image_of_mem f mb) eq)
  · intro B sub both a m
    have side := vertices.2 (B.image f) (Finset.image_subset_image sub) _ (Finset.mem_image_of_mem f m)
    rw [Finset.image_image] at side
    exact side.trans (h.reveal sub both m)

theorem coding (R : Finset Point) : Nonempty (Coding R) := by
  obtain ⟨u,hu⟩ := (vertical (pool R)).exists
  obtain ⟨v,hv⟩ := (horizontal hu).exists
  let U := (pool R).image (shift u v)
  have tags : Set.InjOn (fun p => U.toList.idxOf p) U := by
    intro a ma b _ e
    exact (List.idxOf_inj (Finset.mem_toList.mpr ma)).mp e
  obtain ⟨_,C,_⟩ := (hv.specialize tags).exists
  exact ⟨C⟩

end DCH.Merger.Tie
