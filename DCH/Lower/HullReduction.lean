module

public import DCH.Lower.Reductions
public import DCH.Queries

/-! Section 11 reductions at the public hull interface. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

def taggedSet {n : ℕ} (x : Fin n → ℝ) : Finset Point :=
  Finset.univ.image (taggedPoint x)

theorem taggedSet_card {n : ℕ} (x : Fin n → ℝ) : (taggedSet x).card = n := by
  simp [taggedSet, Finset.card_image_of_injective _ (taggedPoint_injective x)]

/-- Legality holds even when several raw x-coordinates are equal. -/
theorem legal_tagged_insert {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (HullOp.insert (taggedPoint x i)).legal ((Finset.Iio i).image (taggedPoint x)) := by
  intro h
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
  have := taggedPoint_injective x he
  exact (Finset.mem_Iio.mp ha).ne this

theorem legal_extreme_direction (b : ℝ) : ((2*b,1) : ℝ × ℝ) ≠ 0 := by
  intro h
  simpa using congrArg Prod.snd h

theorem valid_fresh_extreme_test {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (p : Point)
    (hp : ValidAnswer (taggedSet x) (.extreme (2*b,1)) (.extreme p)) :
    ((n:ℝ)+1 < b^2 - dot (2*b,1) p) ↔
      ∀ i, (n:ℝ)+1 < (x i - b)^2 + (i.val + 1 : ℝ) := by
  obtain ⟨hp, hmax⟩ := hp
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
  have hdot (q : Point) : dot (2*b,1) q = parabolaScore b q := by
    simp [dot,parabolaScore]
  constructor
  · intro h i
    have he := hmax (taggedPoint x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hdot, hdot] at he
    rw [hdot] at h
    linarith [tagged_extreme_gap x b i]
  · intro h
    rw [hdot, tagged_extreme_gap]
    exact h a

theorem fresh_iff_valid_extreme_tests {n k : ℕ} (z : Input n k) (p : Fin k → Point)
    (hp : ∀ j, ValidAnswer (taggedSet z.1) (.extreme (2*z.2 j,1)) (.extreme (p j))) :
    z ∈ FreshInput n k ↔ StrictMono z.2 ∧
      ∀ j, (n:ℝ)+1 < (z.2 j)^2 - dot (2*z.2 j,1) (p j) := by
  change (_ ∧ _) ↔ _
  refine and_congr_right fun _ => ?_
  exact ⟨fun h j => (valid_fresh_extreme_test _ _ _ (hp j)).2 (fun i => h i j),
    fun h i j => (valid_fresh_extreme_test _ _ _ (hp j)).1 (h j) i⟩

def parabolaPoint (a : ℝ) : Point := (a,-a^2)

/-- Ordinary, unrestricted membership searches on a set reduce to extreme queries
on its parabola image. Missing answers on the empty set are handled separately. -/
theorem valid_extreme_iff_member (S : Finset ℝ) (b : ℝ) (p : Point)
    (hp : ValidAnswer (S.image parabolaPoint) (.extreme (2*b,1)) (.extreme p)) :
    b ∈ S ↔ dot (2*b,1) p = b^2 := by
  obtain ⟨hp,hmax⟩ := hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  constructor
  · intro hb
    have hm := hmax _ (Finset.mem_image_of_mem parabolaPoint hb)
    dsimp [parabolaPoint, dot] at hm ⊢
    nlinarith [sq_nonneg (a-b)]
  · intro he
    dsimp [parabolaPoint, dot] at he
    have : a = b := by nlinarith [sq_nonneg (a-b)]
    exact this ▸ ha

theorem parabola_empty_answer (S : Finset ℝ) (b : ℝ) :
    ValidAnswer (S.image parabolaPoint) (.extreme (2*b,1)) .empty ↔ S = ∅ := by
  simp [ValidAnswer]

end DCH.Lower
