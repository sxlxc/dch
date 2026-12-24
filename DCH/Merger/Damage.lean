module

public import DCH.Merger.Hits
import Mathlib.Tactic

/-! Counting damaged selected records (§4.7, Lemma 14). A finite ordered
subchain may contain both nonvertical support segments and a vertical end.
Hits count with multiplicity on the two rays of each selected point. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

inductive OuterPiece (B : Set Point)
  | edge (e : SupportedEdge B)
  | vertical (v : Point)

def OuterPiece.carrier {B : Set Point} : OuterPiece B → Set Point
  | .edge e => segment ℝ e.a e.b
  | .vertical q => {p | p.1 = q.1 ∧ p.2 ≤ q.2}

namespace PointCertificate
variable {S T : Finset Point} {H : Finset Shortcut}

def leftHits (Q : Finset (PointCertificate S T H)) (U : Set Point) := Q.filter (·.left ∈ U)
def rightHits (Q : Finset (PointCertificate S T H)) (U : Set Point) := Q.filter (·.right ∈ U)

theorem hits_on_union (Q : Finset (PointCertificate S T H)) (U V : Set Point) :
    (leftHits Q (U ∪ V)).card + (rightHits Q (U ∪ V)).card ≤
      ((leftHits Q U).card + (rightHits Q U).card) +
      ((leftHits Q V).card + (rightHits Q V).card) := by
  have hl : leftHits Q (U ∪ V) = leftHits Q U ∪ leftHits Q V := by ext; simp [leftHits]; tauto
  have hr : rightHits Q (U ∪ V) = rightHits Q U ∪ rightHits Q V := by ext; simp [rightHits]; tauto
  rw [hl,hr]
  have := Finset.card_union_le (leftHits Q U) (leftHits Q V)
  have := Finset.card_union_le (rightHits Q U) (rightHits Q V)
  omega

theorem hits_on_pieces (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval)
    (K : Finset (OuterPiece (clippedRegion (upperClosure T) H))) :
    let U := ⋃ k ∈ K, k.carrier
    (leftHits Q U).card+(rightHits Q U).card ≤ 4*K.card := by
  induction K using Finset.induction_on with
  | empty => simp [leftHits,rightHits]
  | insert e K he ih =>
    let U := ⋃ k ∈ K, k.carrier
    have heq : (⋃ k ∈ insert e K, k.carrier) = e.carrier ∪ U := by ext; simp [U]
    dsimp only
    rw [heq,Finset.card_insert_of_notMem he]
    have h₁ := hits_on_union Q e.carrier U
    have h₂ : (leftHits Q e.carrier).card + (rightHits Q e.carrier).card ≤ 4 := by
      cases e with
      | edge e => exact atMostFourRayHits e Q hd
      | vertical v =>
        have hl : leftHits Q (OuterPiece.vertical (B := clippedRegion (upperClosure T) H) v).carrier ⊆
            Q.filter (fun c => c.left.1 = v.1) := fun _ h => by
              obtain ⟨h₁, h₂, _⟩ := Finset.mem_filter.mp h
              exact Finset.mem_filter.mpr ⟨h₁,h₂⟩
        have hr : rightHits Q (OuterPiece.vertical (B := clippedRegion (upperClosure T) H) v).carrier ⊆
            Q.filter (fun c => c.right.1 = v.1) := fun _ h => by
              obtain ⟨h₁, h₂, _⟩ := Finset.mem_filter.mp h
              exact Finset.mem_filter.mpr ⟨h₁,h₂⟩
        exact (Nat.add_le_add (Finset.card_le_card hl) (Finset.card_le_card hr)).trans
          ((verticalRayHits Q hd v.1).trans (by decide))
    change (leftHits Q U).card+(rightHits Q U).card ≤ 4*K.card at ih
    omega

/-- For a consecutive range of abscissas, at most two of the selected
origins have exactly one of their ray occurrences in the range. -/
theorem origin_count_on_slab (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval) (a b : ℝ) :
    let L := Q.filter fun c => c.left.1 ∈ Icc a b
    let R := Q.filter fun c => c.right.1 ∈ Icc a b
    2*(L ∪ R).card ≤ L.card+R.card+2 := by
  let L := Q.filter fun c => c.left.1 ∈ Icc a b
  let R := Q.filter fun c => c.right.1 ∈ Icc a b
  have ⟨hl,hr⟩ := one_partial (u := a) (v := b) Q hd
  have hl' : L \ R = Q.filter (fun c => c.left.1 ∈ Icc a b ∧ c.right.1 ∉ Icc a b) := by
    ext; simp [L,R]; tauto
  have hr' : R \ L = Q.filter (fun c => c.left.1 ∉ Icc a b ∧ c.right.1 ∈ Icc a b) := by
    ext; simp [L,R]; tauto
  rw [←hl'] at hl
  rw [←hr'] at hr
  have hL := Finset.card_sdiff_add_card_inter L R
  have hR := Finset.card_sdiff_add_card_inter R L
  have hU := Finset.card_union_add_card_inter L R
  rw [Finset.inter_comm R L] at hR
  change 2*(L ∪ R).card ≤ L.card+R.card+2
  omega

/-- Counting half of Lemma 14: a contiguous damaged slab covered by the
old two edge remnants and up to three shortcut edges affects ≤11 owners. -/
theorem origins_of_five_pieces (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval)
    (K : Finset (OuterPiece (clippedRegion (upperClosure T) H))) (hK : K.card ≤ 5)
    (a b : ℝ) (hcov : ∀ c ∈ Q, ∀ p ∈ ({c.left,c.right} : Finset Point), p.1 ∈ Icc a b →
      ∃ k ∈ K, p ∈ k.carrier) :
    (Q.filter fun c => c.left.1 ∈ Icc a b ∨ c.right.1 ∈ Icc a b).card ≤ 11 := by
  let U := ⋃ k ∈ K, k.carrier
  let L := Q.filter fun c => c.left.1 ∈ Icc a b
  let R := Q.filter fun c => c.right.1 ∈ Icc a b
  have hl : L ⊆ leftHits Q U := by
    intro c hc
    obtain ⟨hc,h⟩ := Finset.mem_filter.mp hc
    obtain ⟨e,he,hh⟩ := hcov c hc c.left (by simp) h
    exact Finset.mem_filter.mpr ⟨hc,mem_iUnion₂.mpr ⟨e,he,hh⟩⟩
  have hr : R ⊆ rightHits Q U := by
    intro c hc
    obtain ⟨hc,h⟩ := Finset.mem_filter.mp hc
    obtain ⟨e,he,hh⟩ := hcov c hc c.right (by simp) h
    exact Finset.mem_filter.mpr ⟨hc,mem_iUnion₂.mpr ⟨e,he,hh⟩⟩
  have hcnt := hits_on_pieces Q hd K
  change (leftHits Q U).card+(rightHits Q U).card ≤ 4*K.card at hcnt
  have hslab := origin_count_on_slab Q hd a b
  change 2*(L ∪ R).card ≤ L.card+R.card+2 at hslab
  rw [show Q.filter (fun c => c.left.1 ∈ Icc a b ∨ c.right.1 ∈ Icc a b) = L ∪ R by
    ext; simp [L,R]; tauto]
  have := Finset.card_le_card hl
  have := Finset.card_le_card hr
  omega

end PointCertificate
end DCH
