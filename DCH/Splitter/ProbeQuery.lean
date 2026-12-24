module

public import DCH.Splitter.ProbeStep
public import DCH.Splitter.ProtectedSlice
import Mathlib.Tactic

/-! A closed splitter stores its search continuation as a node pointer. The query needs the two color tests and this pointer. A hit carries the actual item and label. A pause returns the continuation for a later coloring. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


def result (row : ℕ → α) : OracleArray.State.Reply c → Answer α
  | .split i _ => .found (row i)
  | .pause t _ => .pause (atState row t)

theorem walk_exact {row : ℕ → α} {test : α → Bool × Bool} {f : Oracle c}
    (colors : ∀i,test (row i)=f.read i) (s : State c) :
    walk test (atState row s) =
      (result row (s.query f).reply,(s.query f).rounds) := by
  have same := step_eq colors s
  rw [OracleArray.State.query]
  split
  · rename_i i hit bound eq
    rw [eq,matchesStep] at same
    exact same
  · rename_i covered eq
    rw [eq,matchesStep] at same
    exact same
  · rename_i t inc small eq
    rw [eq,matchesStep,walk_exact colors t] at same
    exact same
termination_by s.width

inductive Item (α β : Type) where
  | low
  | high
  | real (value : α) (tag : β)

variable {β : Type}

def Item.inspect (test : α → Bool × Bool) : Item α β → Bool × Bool
  | .low => (true,false)
  | .high => (false,true)
  | .real v _ => test v

def tagged (s : Slice α) (label : ℕ → β) (i : ℕ) : Item α β :=
  if hz : i=0 then .low
  else if h : i≤s.size then .real (s.get (i-1) (by omega)) (label i)
  else .high

def resident (s : Slice α) (label : ℕ → β) {c : ProtectedColoring s.size}
    (at_ : State c) := atState (tagged s label) at_

def answer (s : Slice α) (label : ℕ → β) {c : ProtectedColoring s.size} :
    Slice.Answer s c → Answer (Item α β)
  | .cut i _ => .found (tagged s label i)
  | .pause t _ => .pause (resident s label t)

theorem search (s : Slice α) (label : ℕ → β) {old c : ProtectedColoring s.size}
    (state : State old) (shrink : old.Shrinks c) (test : α → Bool × Bool)
    (rep : s.Realizes test c) :
    let out := s.query state shrink test rep
    walk (Item.inspect test) (resident s label state)=(answer s label out.1,out.2) := by
  have colors (i : ℕ) :
      Item.inspect test (tagged s label i)=(s.oracle test c rep).read i := by
    change _=s.inspect test i
    unfold tagged Slice.inspect
    split_ifs <;> rfl
  have exact_ := walk_exact colors (state.shrink shrink)
  rw [resume] at exact_
  unfold Slice.query
  dsimp only
  cases eq : ((state.shrink shrink).query (s.oracle test c rep)).reply with
  | split i free =>
    rw [eq] at exact_
    exact exact_
  | pause next covered =>
    rw [eq] at exact_
    exact exact_

end DCH.OracleArray.ProbeTree
