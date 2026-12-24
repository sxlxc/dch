module

public import DCH.Splitter.ProbeQuery
import Mathlib.Tactic

/-! The two end fingers suffice when the first protected round decides. A one-record header has no hidden pointer to any descendants of the original tree. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


def Node.header : Node α → Node α
  | .empty => .empty
  | .turn pair .. => .turn pair .empty .empty
  | .expand low high .. => .expand low high .empty .empty .empty

theorem Node.header_space (ptr : Node α) : ptr.header.cells ≤ 1 := by
  cases ptr <;> simp [Node.header,Node.cells]

/-- A valid result in one round cannot use a child. -/
private theorem noChild {test : α → Bool × Bool} {x : Answer α} {r : Node α}
    (ok : x≠.invalid) (e : advance (walk test r)=(x,1)) : False := by
  cases r with
  | empty => exact ok (Prod.mk.inj e).1.symm
  | turn | expand =>
    rw [walk] at e
    split at e <;> try split at e
    all_goals simp [advance] at e

def first : Answer α → Answer α
  | .found x => .found x
  | .pause ptr => .pause ptr.header
  | .invalid => .invalid

theorem header_query {test : α → Bool × Bool} {x : Answer α} {ptr : Node α}
    (ok : x≠.invalid) (one : walk test ptr=(x,1)) :
    walk test ptr.header=(first x,1) := by
  cases ptr with
  | empty => exact (ok (Prod.mk.inj one).1.symm).elim
  | turn pair left right =>
    rw [walk] at one
    rw [Node.header,walk]
    cases e : testPair test pair <;> rw [e] at one <;> first
      | exact (noChild ok one).elim
      | rw [←(Prod.mk.inj one).1];rfl
  | expand low high left center right =>
    rw [walk] at one
    rw [Node.header,walk]
    cases e : testPair test low <;> rw [e] at one
    · rw [←(Prod.mk.inj one).1];rfl
    · rw [←(Prod.mk.inj one).1];rfl
    · exact (noChild ok one).elim
    cases g : testPair test high <;> rw [g] at one <;> first
      | exact (noChild ok one).elim
      | rw [←(Prod.mk.inj one).1];rfl

def header (lo hi left right : α) : Node α :=
  .expand (lo,left) (right,hi) .empty .empty .empty

theorem header_start (row : ℕ → α) :
    (atState row (State.start c)).header =
      header (row 0) (row (n+1)) (row 1) (row n) := by
  rw [State.start,atState,layout]
  simp only [Nat.zero_lt_succ,↓reduceIte,one_ne_zero,Nat.add_sub_cancel,Nat.zero_add,
    Nat.sub_self,Nat.min_zero,Nat.min_eq_left (le_max_right 1 n)]
  rfl

theorem start_of_moves {s : State c} (zero : s.moves=0) : s=State.start c := by
  cases s with
  | narrow lo hi k d valid rem w budget =>
    rw [State.moves] at zero
    omega
  | grow lo hi stride k valid pow left right =>
    rw [State.moves] at zero
    subst k
    rw [pow_zero] at pow
    have leftEq : lo=0 := by omega
    have rightEq : hi=n := by have := valid.bounded;omega
    subst lo hi stride
    rfl

end DCH.OracleArray.ProbeTree
