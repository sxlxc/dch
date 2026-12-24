module

public import DCH.Lower.Components

/-! Geometric and order-theoretic decision reductions in Section 11.
A returned key is allowed to be any maximizer or minimizer, including in a tie. -/

@[expose] public section

namespace DCH.Lower

/-- Tangent to the downward parabola at abscissa a, evaluated at time t. -/
noncomputable def tangentAt (a t : ℝ) : ℝ := a^2 - 2*a*t

theorem tangentAt_gap (a b : ℝ) : tangentAt a b + b^2 = (a-b)^2 := by
  unfold tangentAt
  ring

/-- Extracting membership from a kinetic minimum takes one equality comparison. -/
theorem member_iff_tangent_min {S : Set ℝ} {a b : ℝ} (ha : a ∈ S)
    (hmin : ∀ x ∈ S, tangentAt a b ≤ tangentAt x b) :
    b ∈ S ↔ tangentAt a b = -b^2 := by
  constructor
  · intro hb
    have h := hmin b hb
    nlinarith [tangentAt_gap b b, tangentAt_gap a b, sq_nonneg (a-b)]
  · intro h
    have e : (a-b)^2 = 0 := by linarith [tangentAt_gap a b]
    have : a = b := by nlinarith [sq_nonneg (a-b)]
    exact this ▸ ha

/-- Membership obtained from the predecessor oracle, including a missing answer. -/
theorem member_iff_predecessor_eq {S : Set ℝ} {b : ℝ} (p : Option ℝ)
    (hp : match p with
      | none => ∀ a ∈ S, b < a
      | some a => a ∈ S ∧ a ≤ b ∧ ∀ x ∈ S, x ≤ b → x ≤ a) :
    b ∈ S ↔ p = some b := by
  cases p with
  | none =>
    constructor
    · exact fun hb => False.elim ((lt_irrefl b) (hp b hb))
    · intro h; cases h
  | some a =>
    exact ⟨fun hb => congrArg some (le_antisymm hp.2.1 (hp.2.2 b hb le_rfl)),
      fun he => (Option.some.inj he) ▸ hp.1⟩

/-- Point used at the i-th insertion for the fresh-input extreme query reduction. -/
noncomputable def taggedPoint {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ × ℝ :=
  (x i, -(x i)^2 - (i.val + 1 : ℝ))

/-- The line record stores slope and y-intercept. -/
noncomputable def taggedLine {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ × ℝ :=
  (-2*x i, (x i)^2 + (i.val + 1 : ℝ))

theorem taggedPoint_injective {n : ℕ} (x : Fin n → ℝ) : Function.Injective (taggedPoint x) := by
  intro i j h
  have hx := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  simp only [taggedPoint] at hx he
  rw [hx] at he
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith)

theorem taggedLine_injective {n : ℕ} (x : Fin n → ℝ) : Function.Injective (taggedLine x) := by
  intro i j h
  have hs := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  simp only [taggedLine] at hs he
  rw [show x i = x j by linarith] at he
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith)

/-- Dot product in the query direction (2b,1). -/
noncomputable def parabolaScore (b : ℝ) (p : ℝ × ℝ) : ℝ := 2*b*p.1 + p.2

noncomputable def evalLine (l : ℝ × ℝ) (b : ℝ) : ℝ := l.1*b + l.2

theorem tagged_extreme_gap {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    b^2 - parabolaScore b (taggedPoint x i) = (x i - b)^2 + (i.val + 1 : ℝ) := by
  dsimp [taggedPoint, parabolaScore]
  ring

theorem tagged_kinetic_gap {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    evalLine (taggedLine x i) b + b^2 = (x i - b)^2 + (i.val + 1 : ℝ) := by
  dsimp [taggedLine, evalLine]
  ring

/-- Testing every returned extreme decides the thickened disjointness predicate.
The point inputs are fresh for every possible assignment to x. -/
theorem fresh_iff_extreme_tests {n k : ℕ} (z : Input n k) (winner : Fin k → Fin n)
    (hwin : ∀ j i, parabolaScore (z.2 j) (taggedPoint z.1 i) ≤
      parabolaScore (z.2 j) (taggedPoint z.1 (winner j))) :
    z ∈ FreshInput n k ↔ StrictMono z.2 ∧ ∀ j,
      (n:ℝ)+1 < (z.2 j)^2 - parabolaScore (z.2 j) (taggedPoint z.1 (winner j)) := by
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun j => (tagged_extreme_gap _ _ _).symm ▸ h (winner j) j⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i j => ?_⟩
    rw [← tagged_extreme_gap]
    linarith [h j, hwin j i]

/-- The same predicate using actual query times y₁,…,yₖ in increasing order. -/
theorem fresh_iff_kinetic_tests {n k : ℕ} (z : Input n k) (winner : Fin k → Fin n)
    (hwin : ∀ j i, evalLine (taggedLine z.1 (winner j)) (z.2 j) ≤
      evalLine (taggedLine z.1 i) (z.2 j)) :
    z ∈ FreshInput n k ↔ StrictMono z.2 ∧ ∀ j,
      (n:ℝ)+1 < evalLine (taggedLine z.1 (winner j)) (z.2 j) + (z.2 j)^2 := by
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun j => (tagged_kinetic_gap _ _ _).symm ▸ h (winner j) j⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i j => ?_⟩
    rw [← tagged_kinetic_gap]
    linarith [h j, hwin j i]

/-- The membership reductions in Theorems 30 and 31 use opposite batches. -/
theorem disjoint_iff_membership_tests {n k : ℕ} (z : Input n k) :
    (z ∈ DisjointInput n k ↔ StrictMono z.2 ∧ ∀ j, z.2 j ∉ Set.range z.1) ∧
    (z ∈ DisjointInput n k ↔ StrictMono z.2 ∧ ∀ i, z.1 i ∉ Set.range z.2) := by
  simp only [DisjointInput, Set.mem_ofPred_eq, Set.mem_range, not_exists]
  constructor
  · exact and_congr_right fun _ => ⟨fun h j i => h i j, fun h i j => h j i⟩
  · exact and_congr_right fun _ => ⟨fun h i j e => h i j e.symm, fun h i j e => h i j e.symm⟩

end DCH.Lower
