module

public import DCH.Merger.Arc
import Mathlib.Tactic

/-! The two edited edges and every cut meeting them form one connected
arc. Each shortcut has its own interval in the left-to-right boundary order. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

/-- Attach an arbitrary family of intervals to an interval they each
meet. The result remains an interval, including on vertical sides. -/
theorem ordConnected_attach {α : Type*} [LinearOrder α] {ι : Type*}
    (U : Set α) (hu : U.OrdConnected) (F : ι → Set α) (K : Finset ι)
    (hF : ∀ i ∈ K, (F i).OrdConnected) (hM : ∀ i ∈ K, (U ∩ F i).Nonempty) :
    (U ∪ ⋃ i ∈ K, F i).OrdConnected := by
  induction K using Finset.induction_on with
  | empty => simpa using hu
  | insert e K he ih =>
    have old := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    obtain ⟨z,hz,hze⟩ := hM e (by simp)
    let V := U ∪ ⋃ i ∈ K,F i
    have heq : U ∪ ⋃ i ∈ insert e K,F i = V ∪ F e := by
      ext x
      simp [V,or_assoc]
      exact or_congr Iff.rfl or_comm
    rw [heq]
    have het := hF e (by simp)
    have hzm : z ∈ V := Or.inl hz
    refine ⟨?_⟩
    intro x hx y hy t ht
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (old.out hx hy ht)
    · rcases le_total t z with h | h
      · exact Or.inl (old.out hx hzm ⟨ht.1,h⟩)
      · exact Or.inr (het.out hze hy ⟨h,ht.2⟩)
    · rcases le_total t z with h | h
      · exact Or.inr (het.out hx hze ⟨ht.1,h⟩)
      · exact Or.inl (old.out hzm hy ⟨h,ht.2⟩)
    · exact Or.inr (het.out hx hy ht)

namespace PointCertificate
variable {S T : Finset Point} {H : Finset Shortcut}

/-- Cardinal bound in the full traversal order, including cuts occupying
part of either vertical end ray. -/
theorem origins_on_five_piece_arc (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval)
    (K : Finset (OuterPiece (clippedRegion (upperClosure T) H))) (hK : K.card ≤ 5)
    (l : ℝ) (U : Set (ℝ ×ₗ ℝ)) (hu : U.OrdConnected)
    (hcov : ∀ c ∈ Q, ∀ p ∈ ({c.left,c.right} : Finset Point), arcKey l p ∈ U →
      ∃ k ∈ K, p ∈ k.carrier) :
    (Q.filter fun c => arcKey l c.left ∈ U ∨ arcKey l c.right ∈ U).card ≤ 11 := by
  let V := ⋃ k ∈ K, k.carrier
  let L := Q.filter fun c => arcKey l c.left ∈ U
  let R := Q.filter fun c => arcKey l c.right ∈ U
  have hl : L ⊆ leftHits Q V := by
    intro c hc
    obtain ⟨hc,h⟩ := Finset.mem_filter.mp hc
    obtain ⟨e,he,hh⟩ := hcov c hc c.left (by simp) h
    exact Finset.mem_filter.mpr ⟨hc,mem_iUnion₂.mpr ⟨e,he,hh⟩⟩
  have hr : R ⊆ rightHits Q V := by
    intro c hc
    obtain ⟨hc,h⟩ := Finset.mem_filter.mp hc
    obtain ⟨e,he,hh⟩ := hcov c hc c.right (by simp) h
    exact Finset.mem_filter.mpr ⟨hc,mem_iUnion₂.mpr ⟨e,he,hh⟩⟩
  have hcnt := hits_on_pieces Q hd K
  change (leftHits Q V).card+(rightHits Q V).card ≤ 4*K.card at hcnt
  have hslab := origin_count_on_arc Q hd l U hu
  change 2*(L ∪ R).card ≤ L.card+R.card+2 at hslab
  rw [show Q.filter (fun c => arcKey l c.left ∈ U ∨ arcKey l c.right ∈ U) = L ∪ R by
    ext; simp [L,R]; tauto]
  have := Finset.card_le_card hl
  have := Finset.card_le_card hr
  omega

end PointCertificate
end DCH
