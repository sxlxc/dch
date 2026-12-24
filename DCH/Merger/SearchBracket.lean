module

public import DCH.Merger.SearchCharge
import Mathlib.Tactic

/-! Activate a joined splitter over a candidate slice. The actual
decision uses just the three stored block sizes. The ceiling and remaining
rounds certify the bisection bound and do not determine probe positions. -/
@[expose] public section
namespace DCH.Merger
open OracleArray ProtectedSearch
variable {n a h : ℕ} {c : ProtectedColoring n}

def activateBracket (ok : Valid c a h) : State c :=
  let d := min a (n-h)
  let k := d.log2+1
  if small : h-a ≤ d then
    .narrow a h k (min (h-a) k) ok (min_le_right _ _) (by
      rcases le_total (h-a) k with l|r
      · rw [min_eq_left l]
        exact Nat.lt_two_pow_self
      · rw [min_eq_right r]
        exact Nat.lt_of_le_of_lt small Nat.lt_log2_self) (by
      intro i lo hi
      have monotone : d ≤ min i (n+1-i) := by unfold d; omega
      exact Nat.add_le_add_right (FingerTree.log2_mono_of_le monotone) 1)
  else State.start c

theorem activateBracket_release (ok : Valid c a h) :
    3*(min a (n-h)).log2 ≤ searchSpent (activateBracket ok).moves+3*(h-a) := by
  unfold activateBracket
  dsimp only
  split
  · simp only [State.moves,searchSpent_eq]
    omega
  · have := Nat.log2_le_self (min a (n-h))
    omega

theorem activateBracket_credit (ok : Valid c a h) :
    SplitArray.potential n ≤ SplitArray.potential a + SplitArray.potential (n-h) +
      6*(h-a) + searchSpent (activateBracket ok).moves := by
  have ha := ok.ordered
  have hb := ok.bounded
  have l := FingerTree.log2_mono_of_le (show a ≤ n by omega)
  have r := FingerTree.log2_mono_of_le (Nat.sub_le n h)
  have top := Nat.log2_le_self n
  have release := activateBracket_release ok
  unfold SplitArray.potential
  rcases le_total a (n-h) with h₁|h₂
  · rw [min_eq_left h₁] at release
    omega
  · rw [min_eq_right h₂] at release
    omega

end DCH.Merger
