module

public import DCH.Lower.DisjointTree
public import DCH.Lower.FixedGaps

/-! Theorems 30 and 31 for an algebraic real-RAM implementing membership. -/

@[expose] public section

namespace DCH.Lower

open MvPolynomial AlgebraicTree PolynomialRegion

/-- Use the cost of a pooled batch of calls to obtain an input-size uniform depth
bound for the decision tree of the reduction. -/
theorem membership_batch_depth {C : Type} {P : MembershipProgram C} {kin rep}
    (hs : MembershipSpec P kin rep) {I q : ℕ → ℝ} {F : ℝ}
    (hbudget : ∀ (xs ys : List ℝ), (kin = true → ys.Pairwise (· ≤ ·)) →
      ∀ bs s c, MembershipBatch P P.empty (xs.map .insert ++ ys.map .member) bs s c →
      c ≤ F * (xs.length * I xs.length + ys.length * q xs.length))
    {n k : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n) (xs ys : List (Fin n ⊕ Fin k))
    (keyOrder : ∀ x : Fin n ⊕ Fin k → ℝ, ((Ykeys n k).map x).Pairwise (· < ·) →
      kin = true → (ys.map x).Pairwise (· ≤ ·))
    (membership : ∀ x : Fin n ⊕ Fin k → ℝ, inputHomeomorph n k x ∈ DisjointInput n k ↔
      ((Ykeys n k).map x).Pairwise (· < ·) ∧ ∀ b ∈ ys.map x, b ∉ xs.map x) :
    n * Real.logb 2 k / 57 ≤ (⌊F * (xs.length * I xs.length + ys.length * q xs.length)⌋₊ : ℕ) +
      2 + 2*(k:ℝ) + 3 := by
  have _ := hkn
  let fuel := ⌊F * (xs.length * I xs.length + ys.length * q xs.length)⌋₊
  let seed : Fin n ⊕ Fin k := .inr ⟨0,by omega⟩
  let t := disjointOrderTree P seed fuel (Ykeys n k) xs ys
  have htree := disjointOrderTree_correct hs seed fuel (Ykeys n k) xs ys keyOrder
    (fun x bs s c ho hc => (Nat.le_floor <| by
      simpa using hbudget _ _ (keyOrder x ho) bs s c hc))
  have heq : (inputHomeomorph n k) ⁻¹' DisjointInput n k =
      {x | ((Ykeys n k).map x).Pairwise (· < ·) ∧ ∀ b ∈ ys.map x, b ∉ xs.map x} := by
    ext x; exact membership x
  rw [←heq] at htree
  have hb := disjoint_height hk t htree
  simpa [fuel] using hb

theorem kinetic_membership_insert {C : Type} {P : MembershipProgram C} {rep}
    (hs : MembershipSpec P true rep) {I q : ℕ → ℝ} (budget : MembershipBatchBudget P true I q)
    (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    ∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A * I n := by
  obtain ⟨F,hF,hbudget⟩ := budget
  refine ⟨229*(F+5),by linarith,fun n hn => ?_⟩
  apply insert_of_mixed_budget hn (hi n) (hq n) (show 1 ≤ F+5 by linarith)
  intro k hk hkn
  have hm := membership_batch_depth hs hbudget hk hkn (Xkeys n k) (Ykeys n k)
    (fun _ ho _ => ho.imp (fun h => le_of_lt h)) input_iff_lists
  simp only [length_Xkeys,length_Ykeys] at hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hiR : 0 ≤ (n:ℝ)*I n := mul_nonneg hnR.le (by linarith [hi n])
  have hqR : 0 ≤ (k:ℝ)*q n := mul_nonneg (by linarith) (by linarith [hq n])
  have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ F) (add_nonneg hiR hqR))
  nlinarith [mul_nonneg (show 0 ≤ F by linarith) (show 0 ≤ (n:ℝ)+k by positivity)]

theorem membership_query {C : Type} {P : MembershipProgram C} {rep}
    (hs : MembershipSpec P false rep) {I q : ℕ → ℝ} (budget : MembershipBatchBudget P false I q)
    (hi : ∀ k, 0 ≤ I k) (hq : ∀ k, 0 ≤ q k) :
    ∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k := by
  obtain ⟨F,hF,hbudget⟩ := budget
  refine ⟨57*F,by linarith,fun k hk => ?_⟩
  have hqk := query_of_mixed_budget (k := k) (F*q k) (F*(k*I k)+2*k+5) (by
    intro n hn
    have hm := membership_batch_depth hs hbudget hk hn (Ykeys n k) (Xkeys n k)
      (fun _ _ h => by contradiction) input_iff_swapped_lists
    simp only [length_Xkeys,length_Ykeys] at hm
    have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ F)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg k) (hi k)) (mul_nonneg (Nat.cast_nonneg n) (hq k))))
    nlinarith)
  linarith

end DCH.Lower
