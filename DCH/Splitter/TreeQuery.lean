module

public import DCH.Splitter.LocatePivot
import Mathlib.Tactic

/-! Public closed/split interface of the ranked tree splitter. A query returns
either two open balanced trees with their shared pivot or a persistent cursor
for the next shrinking coloring. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree ProtectedSearch
variable {ι β : Type*} {t : Links ι ℕ} {L : Layout t} {xs : List β}

structure Closed (v : LiveLeaves t L xs) where
  colors : ProtectedColoring L.n
  position : State colors

def close (v : LiveLeaves t L xs) : Closed v :=
  let c : ProtectedColoring L.n := ⟨⟨L.n,by omega⟩,0⟩
  ⟨c,start c v.fingers.left v.fingers.right v.aligned.firstLevel v.aligned.lastLevel
    (by have := v.aligned.first.1; omega)
    (by have := v.aligned.last.2; have := L.bounded v.fingers.right
        have := L.nonempty v.fingers.right; omega)⟩

inductive Response (v : LiveLeaves t L xs)
  | split (rank : ℕ) (result : PivotResult β)
  | pause (next : Closed v)

structure QueryResult (v : LiveLeaves t L xs) (c : ProtectedColoring L.n) where
  response : Response v
  visits : ℕ
  sound : match response with
    | .pause next => next.colors = c ∧ ∀ i, ¬ c.Uncolored i
    | .split i r => c.Uncolored i ∧ r.left.items = xs.take i ∧
        r.right.items = xs.drop (i-1) ∧ r.left.items.getLast? = some r.pivot ∧
        r.right.items.head? = some r.pivot

def Closed.query {v : LiveLeaves t L xs} (s : Closed v) (c : ProtectedColoring L.n)
    (hm : s.colors.Shrinks c) : QueryResult v c :=
  let scan := run (s.position.shrinks hm)
  match scan.reply with
  | .pause next covered => ⟨.pause ⟨c,next⟩,scan.rounds,rfl,covered⟩
  | .found i ok =>
    let result := v.applySplit i ok.real
    ⟨.split i result,scan.rounds+result.visits,ok,v.applySplit_spec i ok.real⟩

/-- A build with no input has an exact, permanent coverage result. -/
theorem empty_covered (c : ProtectedColoring 0) : ∀ i, ¬ c.Uncolored i :=
  fun _ h => Nat.not_lt_of_ge h.real.2 h.real.1

end DCH.SplitterTree
