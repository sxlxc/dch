module

public import DCH.IntervalTree.AddressLayout
import Mathlib.Tactic

/-! Compare the two activity endpoints with the cached extremes of an
actual owner. The comparisons also decide containment for unbounded
activity intervals, without an endpoint at infinity in a query. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels
open Set BTree.Addressed Envelope

def fits (z : Site) (lo hi : EReal) := z.lo≤encode lo ∧ encode hi≤z.hi

theorem encode_bounded (a : EReal) : encode a ∈ Icc (-1) 1 := by
  simpa using And.intro (strict.monotone (bot_le : ⊥≤a)) (strict.monotone (le_top : a≤⊤))

theorem fits_iff (z : Site) (I : Range) (width : I.lo<I.hi) :
    fits z I.lo I.hi ↔ I.points ⊆ finite ⁻¹' z.span := by
  have ab := strict width
  have low := (encode_bounded I.lo).1
  have high := (encode_bounded I.hi).2
  have inside (x : ℝ) : x ∈ I.points ↔ finite x ∈ Icc (encode I.lo) (encode I.hi) := by
    rw [←range_correct I]; exact and_congr EReal.coe_le_coe_iff EReal.coe_le_coe_iff
  constructor
  · intro ⟨l,r⟩ x hx; exact Icc_subset_Icc l r ((inside _).mp hx)
  · intro cover
    constructor
    · by_contra! bad
      obtain ⟨y,ly,yr⟩ := exists_between (lt_min ab bad)
      have valid : y ∈ Ioo (-1) 1 := ⟨low.trans_lt ly,(yr.trans_le (min_le_left ..)).trans_le high⟩
      have sample : decode y ∈ I.points := (inside _).mpr (by rw [finite_decode valid]; exact ⟨ly.le,(yr.trans_le (min_le_left ..)).le⟩)
      have below := (cover sample).1; change z.lo≤finite (decode y) at below; rw [finite_decode valid] at below
      exact ((yr.trans_le (min_le_right ..)).not_ge below)
    · by_contra! bad
      obtain ⟨y,ly,yr⟩ := exists_between (max_lt ab bad)
      have valid : y ∈ Ioo (-1) 1 := ⟨low.trans_lt ((le_max_left ..).trans_lt ly),yr.trans_le high⟩
      have sample : decode y ∈ I.points := (inside _).mpr (by rw [finite_decode valid]; exact ⟨((le_max_left ..).trans_lt ly).le,yr.le⟩)
      have above := (cover sample).2; change finite (decode y)≤z.hi at above; rw [finite_decode valid] at above
      exact (((le_max_right ..).trans_lt ly).not_ge above)

end DCH.IntervalTree.Sentinels
