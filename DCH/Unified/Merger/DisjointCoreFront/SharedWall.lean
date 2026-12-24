module
public import DCH.Unified.Merger.DisjointCoreFront.SelectedCapacity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.HitCapacity
open scoped Classical

/-- A wall and the outgoing edge at its top are different pieces.
The two individual bounds alone do not justify merging their slots. -/
theorem shared_left_wall :
    let U := segment ℝ edge.a edge.b ∪ {p : Point | p.1 = edge.a.1 ∧ p.2 ≤ edge.a.2}
    5 ≤ (sample.filter fun c => c.left ∈ U).card +
      (sample.filter fun c => c.right ∈ U).card := by
  intro U
  have hit : first.left ∈ U := .inr (by
    change (1:ℝ)-1 = 0 ∧ (-4:ℝ)-1*1 ≤ 0
    norm_num)
  have miss : first.left ∉ segment ℝ edge.a edge.b := by
    rintro ⟨a,b,_,_,_,eq⟩
    have ht := congrArg Prod.snd eq
    change a*0+b*0 = (-4:ℝ)-1*1 at ht
    norm_num at ht
  have lt := Finset.card_lt_card (show (sample.filter fun c => c.left ∈ segment ℝ edge.a edge.b)
      ⊂ (sample.filter fun c => c.left ∈ U) from by
    refine ⟨fun _ m => ?_,fun sub => miss (Finset.mem_filter.mp
      (sub (Finset.mem_filter.mpr ⟨by simp [sample],hit⟩))).2⟩
    obtain ⟨m,h⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨m,.inl h⟩)
  have le := Finset.card_le_card (show (sample.filter fun c => c.right ∈ segment ℝ edge.a edge.b)
      ⊆ (sample.filter fun c => c.right ∈ U) from by
    intro c m
    obtain ⟨m,h⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨m,.inl h⟩)
  have four := sample_hits
  omega

end DCH.Unified.Merger.DisjointCoreFront.HitCapacity
