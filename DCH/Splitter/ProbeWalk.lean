module

public import DCH.Splitter.OracleArray
import Mathlib.Tactic

/-! A search on a linked tree of neighboring candidate pairs. A node stores either one pair and two child links, or two pairs and three child links. Each step performs at most four tests and follows at most one child. Suspension returns the current node. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


inductive Node (α : Type) where
  | empty
  | turn (point : α × α) (left right : Node α)
  | expand (low high : α × α) (left center right : Node α)

inductive Decision (α : Type) where
  | found (item : α)
  | pause
  | left
  | right

inductive Answer (α : Type) where
  | found (item : α)
  | pause (here : Node α)
  | invalid

abbrev Result (α : Type) := Answer α × ℕ

def testPair (test : α → Bool × Bool) (pair : α × α) : Decision α :=
  let a := test pair.1
  let b := test pair.2
  if a=(false,false) then .found pair.1
  else if b=(false,false) then .found pair.2
  else if a.1 && b.2 then .pause
  else if a.1 then .right else .left

def advance (z : Result α) : Result α := (z.1,z.2+1)

/-- The clock counts constant-size rounds, exactly as for the protected
splitter query. No rank or arithmetic operation chooses the next record. -/
def walk (test : α → Bool × Bool) : Node α → Result α
  | .empty => (.invalid,0)
  | .turn pair left right =>
    match testPair test pair with
    | .found x => (.found x,1)
    | .pause => (.pause (.turn pair left right),1)
    | .left => advance (walk test left)
    | .right => advance (walk test right)
  | .expand low high left center right =>
    match testPair test low with
    | .found x => (.found x,1)
    | .pause => (.pause (.expand low high left center right),1)
    | .left => advance (walk test left)
    | .right =>
      match testPair test high with
      | .found x => (.found x,1)
      | .pause => (.pause (.expand low high left center right),1)
      | .left => advance (walk test center)
      | .right => advance (walk test right)

def neighbors (row : ℕ → α) (i : ℕ) := (row i,row (i+1))

def interpret (row : ℕ → α) : Action → Decision α
  | .found i => .found (row i)
  | .suspend => .pause
  | .left => .left
  | .right => .right

theorem probe_eq {row : ℕ → α} {test : α → Bool × Bool} {f : Oracle c}
    (colors : ∀i,test (row i)=f.read i) (i : ℕ) :
    testPair test (neighbors row i)=interpret row (probe f.read i) := by
  simp only [testPair,neighbors,colors,probe]
  split_ifs <;> rfl

end DCH.OracleArray.ProbeTree
