module

public import DCH.Merger.Machine.BridgeRequestEvent

/-! Cost of all searches issued by the tagged work list. Finite crossings
use the bounded multiplicity on distinct output edges, while the four ray
tags may name the same output edge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Overlay
open scoped Classical

/-- The native search cost for a set of scheduled events is linear in the
number of events plus the number of distinct source points departed. This
allows repeated final edges among the ray tags. -/
theorem tagged_search_budget {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points)
    (ex : exclusive J) (Z : Finset Tagged) (issued : Z ⊆ J.eventSet) (run : Tagged → ExecutedSearch)
    (assigned : ∀ z ∈ Z, Assigned J z (run z).finish)
    {P : Finset (Point × Point)} (tables : ∀ z ∈ Z, (run z).UsesTable P) (small : P.card ≤ 12) :
    let moved := Z.biUnion (fun z => (run z).departed.toFinset)
    ∑ z ∈ Z, searchCost (run z).departed.length ≤ Z.card * searchCost 0 + moved.card * 18 * (iteration.cost + 2) := by
  let finite := Z.filter (fun z => z.tag = .finite)
  let rays := Z.filter (fun z => z.tag ≠ .finite)
  let edge := fun z => (run z).finish
  let E := finite.image edge
  let moved := Z.biUnion (fun z => (run z).departed.toFinset)
  let _ : Nonempty Tagged := ⟨⟨(0,0),.finite⟩⟩
  have inj : Set.InjOn edge (finite : Set Tagged) := finite_search_injective ok gp ex Z issued edge assigned
  let byEdge := fun e => run (Function.invFunOn edge (finite : Set Tagged) e)
  have inverse {z} (h : z ∈ finite) : byEdge (edge z) = run z := congrArg run (inj.leftInvOn_invFunOn h)
  have covered {z} (h : z ∈ Z) : (run z).departed.toFinset ⊆ moved := Finset.subset_biUnion_of_mem (fun z => (run z).departed.toFinset) h
  have sub {z} (h : z ∈ finite) : z ∈ Z := (Finset.mem_filter.mp h).1
  have finiteBudget := native_search_budget (E := E) (S := J.points) byEdge
    (fun e h => by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact (assigned z (sub hz)).1)
    (fun e h => by obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h; rw [inverse hz])
    (fun e h => by obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h; rw [inverse hz]; exact tables z (sub hz)) small
  have eqCost : ∑ e ∈ E, searchCost (byEdge e).departed.length =
      ∑ z ∈ finite, searchCost (run z).departed.length := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl (fun z h => by rw [inverse h])
  have inMoves : visited E byEdge ⊆ moved := Finset.biUnion_subset.mpr (fun e h => by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    rw [inverse hz]
    exact covered (sub hz))
  rw [eqCost,show E.card = finite.card from Finset.card_image_of_injOn inj] at finiteBudget
  have rayBudget := ray_search_budget ok gp ex Z issued run
  have rayMoves : rays.biUnion (fun z => (run z).departed.toFinset) ⊆ moved :=
    Finset.biUnion_subset.mpr (fun _ h => covered (Finset.mem_filter.mp h).1)
  let c := iteration.cost + 2
  have finiteCap := Nat.mul_le_mul_right c (Nat.mul_le_mul_right 14 (Finset.card_le_card inMoves))
  have rayCap := Nat.mul_le_mul_right c (Nat.mul_le_mul_right 4 (Finset.card_le_card rayMoves))
  have total := Nat.add_le_add (finiteBudget.trans (Nat.add_le_add_left finiteCap _))
    (rayBudget.trans (Nat.add_le_add_left rayCap _))
  calc
    _ = (∑ z ∈ finite, searchCost (run z).departed.length) + ∑ z ∈ rays, searchCost (run z).departed.length :=
      (Finset.sum_filter_add_sum_filter_not ..).symm
    _ ≤ _ := total
    _ = (finite.card + rays.card) * searchCost 0 + moved.card * 18 * c := by ring
    _ = _ := by rw [show finite.card + rays.card = Z.card from Finset.card_filter_add_card_filter_not _]

/-- For an actual edit, the start-up terms of the searches are paid by
the replacement packet length, including when its length is zero. -/
theorem replacement_search_budget {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) (Z : Finset Tagged)
    (scheduled : Z ⊆ requests I (I.replace d p L) p) (run : Tagged → ExecutedSearch)
    (assigned : ∀ z ∈ Z, Assigned (I.replace d p L) z (run z).finish)
    {P : Finset (Point × Point)} (tables : ∀ z ∈ Z, (run z).UsesTable P) (small : P.card ≤ 12) :
    let moved := Z.biUnion (fun z => (run z).departed.toFinset)
    ∑ z ∈ Z, searchCost (run z).departed.length ≤
      (2 * L.length + 20) * searchCost 0 + moved.card * 18 * (iteration.cost + 2) := by
  have issued : Z ⊆ (I.replace d p L).eventSet := by
    intro z hz
    rcases Finset.mem_union.mp (scheduled hz) with added | old
    · exact (Finset.mem_sdiff.mp added).1
    · exact (Finset.mem_inter.mp (Finset.mem_filter.mp old).1).2
  have size := (Finset.card_le_card scheduled).trans (requests_card ok legal oldGP gp ex ex')
  exact (tagged_search_budget legal.result gp ex' Z issued run assigned tables small).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _)

end DCH.Merger.Physical.BridgeCode
