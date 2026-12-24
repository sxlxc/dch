module

public import DCH.Merger.Hidden
import Mathlib.Tactic

/-! # Maintaining the hidden interval through successive singleton replacements -/

@[expose] public section

namespace DCH.Merger

/-- Scan the old hidden range from both anchors. Its interior that neither
scan reports is exactly the next hidden range. No scan visits this surviving
interior. The new fingers are the most recently emitted point on each side,
falling back to the previous finger when that side emits nothing. -/
theorem update_hidden_singleton {B : Finset Point} {old c : Point} {P H Q : List Point}
    (base : BaseChain B (P++H++Q)) (prior : HiddenInterval B old H P.getLast? Q.head?)
    (fresh : c ∉ B) (visible : c ∈ upperVertices (insert c B : Finset Point))
    (shrink : upperClosure (insert c B : Finset Point) ⊆ upperClosure (insert old B : Finset Point)) :
    let lo := (startLeft c P.getLast? H).1
    let hi := (startRight c Q.head? H.reverse).1.reverse
    ∃ K, H = lo++K++hi ∧
      HiddenInterval B c K (lo.getLast?.or P.getLast?) (hi.head?.or Q.head?) := by
  classical
  let lo := (startLeft c P.getLast? H).1
  let hi := (startRight c Q.head? H.reverse).1.reverse
  obtain ⟨hl,_⟩ := startLeft_correct c prior.left
  obtain ⟨hr,_⟩ := startRight_correct c prior.right
  have ml (q : Point) : q ∈ lo ↔ q ∈ H ∧ q.1 < c.1 ∧ q ∈ upperVertices (insert c B : Finset Point) := by
    dsimp [lo]; rw [hl]; simp
  have mr (q : Point) : q ∈ hi ↔ q ∈ H ∧ c.1 < q.1 ∧ q ∈ upperVertices (insert c B : Finset Point) := by
    dsimp [hi]; rw [hr]; simp
  have pre := startLeft_prefix c P.getLast? H
  have suf : hi.IsSuffix H := by simpa [hi] using (startRight_prefix c Q.head? H.reverse).reverse
  obtain ⟨K,hK⟩ := prefix_suffix_split pre suf
    (fun q h₁ h₂ => ((ml q).mp h₁).2.1.asymm (((mr q).mp h₂).2.1))
  have cut : H = lo++K++hi := hK
  refine ⟨K,cut,?_⟩
  have newBase : BaseChain B ((P++lo)++K++(hi++Q)) := by
    simpa only [cut,List.append_assoc] using base
  obtain ⟨winL,winR⟩ := windows_of_split newBase
  simp only [List.getLast?_append] at winL
  simp only [List.head?_append] at winR
  have order : (lo++K++hi).Pairwise (fun p q => p.1 < q.1) := cut ▸ prior.increasing
  obtain ⟨hLK,_,hKhi⟩ := List.pairwise_append.mp order
  obtain ⟨_,ks,hLk⟩ := List.pairwise_append.mp hLK
  refine ⟨?_,ks,winL,winR⟩
  intro q
  constructor
  · intro hqK
    have hqH : q ∈ H := by rw [cut]; simp [hqK]
    have hb := ((prior.missing _).mp hqH).1
    refine ⟨hb,?_⟩
    intro hv
    rcases lt_trichotomy q.1 c.1 with h₁ | he | h₂
    · exact (lt_irrefl _) (hLk _ ((ml q).mpr ⟨hqH,h₁,hv⟩) _ hqK)
    · exact fresh ((upperVertex_x_injective hv visible he) ▸ hb)
    · exact (lt_irrefl _) (hKhi _ (List.mem_append_right _ hqK) _ ((mr q).mpr ⟨hqH,h₂,hv⟩))
  · rintro ⟨hb,hn⟩
    have hold : q ∉ upperVertices (insert old B : Finset Point) := fun hv =>
      hn (upperVertex_persists shrink hv (Finset.mem_insert_of_mem hb))
    have hqH := (prior.missing _).mpr ⟨hb,hold⟩
    rw [cut] at hqH
    rcases List.mem_append.mp hqH with hq₁ | hqhi
    · rcases List.mem_append.mp hq₁ with hqlo | hqK
      · exact (hn ((ml q).mp hqlo).2.2).elim
      · exact hqK
    · exact (hn ((mr q).mp hqhi).2.2).elim

end DCH.Merger
