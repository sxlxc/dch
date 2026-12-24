module

public import DCH.Perturb.FixedWeight
import Mathlib.Tactic

/-! Each forbidden incidence depends only on the heights of at most six columns, even when the whole input is arbitrarily large. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

variable {P : MvPolynomial Point ℝ} {D : Finset Point}

theorem local_condition (m : P∈conditions D) :
    ∃T : Finset Point,T⊆D ∧ T.card≤6 ∧
      ∀f g : Point → ℝ,(∀p∈T,f p=g p) → MvPolynomial.eval f P=MvPolynomial.eval g P := by
  rcases Finset.mem_union.mp (Finset.mem_erase.mp m).2 with a|b
  · obtain ⟨⟨p,q,r⟩,mem,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨hp,hq,hr⟩ : p∈D ∧ q∈D ∧ r∈D := by simpa using mem
    refine ⟨[p,q,r].toFinset,?_,(List.toFinset_card_le [p,q,r]).trans (show 3≤6 by decide),?_⟩
    · intro x h
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> assumption
    intro f g eq
    simp [orient,coeffA,coeffB,coeffC,eq p (by simp),eq q (by simp),eq r (by simp)]
  obtain ⟨⟨⟨p,q⟩,⟨r,s⟩,u,v⟩,mem,rfl⟩ := Finset.mem_image.mp b
  simp only [Finset.mem_product] at mem
  obtain ⟨⟨hp,hq⟩,⟨hr,hs⟩,hu,hv⟩ := mem
  refine ⟨[p,q,r,s,u,v].toFinset,?_,List.toFinset_card_le _,?_⟩
  · intro x h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  intro f g eq
  simp [detLines,coeffA,coeffB,coeffC,eq p (by simp),eq q (by simp),eq r (by simp),
    eq s (by simp),eq u (by simp),eq v (by simp)]

/-- A separate interpolation witness per condition suffices. No witness
is evaluated during a geometric comparison. -/
theorem weight_witness (m : P∈conditions D) (hx : Set.InjOn Prod.fst (↑D : Set Point))
    (f : Point → ℝ) :
    ∃w : Weights,MvPolynomial.eval (fun p => f p+weight w p) P ≠ 0 := by
  obtain ⟨T,sub,cap,locality⟩ := local_condition m
  obtain ⟨v,hv⟩ : ∃v : Point → ℝ,MvPolynomial.eval v P ≠ 0 := by
    by_contra! h
    exact (Finset.mem_erase.mp m).1 (MvPolynomial.funext fun v => by rw [h v,map_zero])
  obtain ⟨w,hw⟩ := interpolate (hx.mono sub) cap (fun p => v p-f p)
  refine ⟨w,?_⟩
  rw [locality _ v (fun p h => by rw [hw _ h];ring)]
  exact hv

end DCH.Perturb.Fixed
