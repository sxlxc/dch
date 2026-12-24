module

public import DCH.Merger.SearchActivation
public import DCH.Splitter.ProbeCreate
import Mathlib.Tactic

/-! Quantify the unused part of a suspended join's potential. Every fresh element pays one extra unit when the three-block handle first becomes an ordinary cursor. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


variable {n a h : ℕ} {c : ProtectedColoring n}

private theorem twice_log (x : ℕ) : 2*x.log2 ≤ x := by
  by_cases z : x=0
  · simp [z]
  have grow (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      by_cases hz : k=0
      · simp [hz]
      omega
  exact (grow _).trans ((Nat.le_log2 z).mp le_rfl)

theorem release (ok : Valid c a h) :
    3*(min a (n-h)).log2 ≤ searchSpent (activateBracket ok).moves+2*(h-a) := by
  unfold activateBracket
  dsimp only
  split
  · simp only [State.moves,searchSpent_eq]
    omega
  · have := twice_log (min a (n-h))
    omega

theorem credit (ok : Valid c a h) :
    SplitArray.potential n+(h-a) ≤ SplitArray.potential a + SplitArray.potential (n-h) +
      6*(h-a) + searchSpent (activateBracket ok).moves := by
  have ha := ok.ordered
  have hb := ok.bounded
  have l := FingerTree.log2_mono_of_le (show a ≤ n by omega)
  have r := FingerTree.log2_mono_of_le (Nat.sub_le n h)
  have top := Nat.log2_le_self n
  have bound := release ok
  unfold SplitArray.potential
  rcases le_total a (n-h) with left|right
  · rw [min_eq_left left] at bound
    omega
  · rw [min_eq_right right] at bound
    omega

variable {xs : List ℝ}

theorem join_credit (j : SplitterJoin.Closed xs) :
    SplitArray.potential xs.length+j.blocks.fresh.length ≤
      joinedAnswerCredit (.pause (.joined j))+searchSpent (cursorOf (.joined j)).moves := by
  have len := congrArg List.length j.contents
  simp only [SplitterJoin.Blocks.items,List.length_append,←j.blocks.left.size_ok,←j.blocks.right.size_ok] at len
  have stop := j.stop_ok
  have value := credit j.valid.bracket
  rw [show xs.length-j.stop = j.blocks.right.size by omega,
      show j.stop-j.blocks.left.size = j.blocks.fresh.length by omega] at value
  exact value

end DCH.OracleArray.ProbeTree.Junction
