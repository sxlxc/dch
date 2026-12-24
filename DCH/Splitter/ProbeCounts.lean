module

public import DCH.Splitter.ProbeQuery
import Mathlib.Tactic

/-! Exact color-evaluation count on a linked search. Each round loads a pair of adjacent candidate pointers. Only the right answer of the first expansion probe can trigger another such load. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


def tests (test : α → Bool × Bool) : Node α → ℕ
  | .empty => 0
  | .turn pair left right =>
      match testPair test pair with
      | .found _ | .pause => 2
      | .left => 2+tests test left
      | .right => 2+tests test right
  | .expand low high left center right =>
      match testPair test low with
      | .found _ | .pause => 2
      | .left => 2+tests test left
      | .right =>
        match testPair test high with
        | .found _ | .pause => 4
        | .left => 4+tests test center
        | .right => 4+tests test right

theorem tests_le (test : α → Bool × Bool) (root : Node α) :
    tests test root ≤ 4*(walk test root).2 := by
  induction root with
  | empty => exact le_rfl
  | turn pair l r il ir =>
    rw [tests,walk]
    cases testPair test pair <;> simp only [advance] <;> omega
  | expand lo hi l m r il im ir =>
    rw [tests,walk]
    cases testPair test lo <;> cases testPair test hi <;> simp only [advance] <;> omega

end DCH.OracleArray.ProbeTree
