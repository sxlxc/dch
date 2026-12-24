module

public import DCH.Merger.SearchBracket
public import DCH.Merger.JoinedQuery
import Mathlib.Tactic

/-! The array cursor for a suspended join uses the retained interval. No scan
of the two existing trees or the intervening deque is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical

variable {xs : List ℝ}

def cursorOf : (s : Closed ℝ xs) → State s.colors
  | .joined j => activateBracket j.valid.bracket
  | .tree _ _ t => State.start t.colors
  | .empty _ => State.start _

theorem cursor_credit (s : Closed ℝ xs) :
    SplitArray.potential xs.length ≤ joinedAnswerCredit (.pause s)+searchSpent (cursorOf s).moves := by
  cases s with
  | empty same =>
    subst xs
    exact le_rfl
  | tree b ne st =>
    change SplitArray.potential xs.length ≤ SplitArray.potential b.size+0
    rw [b.size_ok,Nat.add_zero]
  | joined j =>
    have len := congrArg List.length j.contents
    simp only [SplitterJoin.Blocks.items,List.length_append,←j.blocks.left.size_ok,←j.blocks.right.size_ok] at len
    have stop := j.stop_ok
    have value := activateBracket_credit j.valid.bracket
    rw [show xs.length-j.stop = j.blocks.right.size by omega,
        show j.stop-j.blocks.left.size = j.blocks.fresh.length by omega] at value
    exact value

end DCH.Merger
