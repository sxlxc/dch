module

public import DCH.Splitter.ProbeDynamicJoin
import Mathlib.Tactic

/-! Before activation the paper's three-block query advances through the fresh packet. Each right turn moves the live finger to its successor. The last physical test and the transfer count match SplitterJoin.query exactly. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {t : Tape α} {row : ℕ → α} {n a b i : ℕ}
  {test : α → Bool × Bool} {c : ProtectedColoring n}

inductive Stage (t : Tape α) (test : α → Bool × Bool) : α → Option α → ℕ → Prop
  | stop {u} (pause : testPair test (u,t.next u)=.pause) : Stage t test u none 0
  | split {u p} (hit : testPair test (u,t.next u)=.found p) : Stage t test u (some p) 0
  | next {u out m} (right : testPair test (u,t.next u)=.right)
      (tail : Stage t test (t.next u) out m) : Stage t test u out (m+1)

def found (row : ℕ → α) : Outcome → Option α
  | .found i => some (row i)
  | .suspended => none

theorem stage (ok : t.Maps n row) (bits : Marks n row test c) {a : ℕ}
    (v : SplitterJoin.Valid c a b) :
    let q := SplitterJoin.query c a b v
    Stage t test (row a) (found row q.outcome) q.transfers := by
  have before := v.bracket.ordered.trans v.bracket.bounded
  have pair := marks_pair ok bits before
  rw [SplitterJoin.query]
  split
  · rename_i i e
    rw [e] at pair
    exact .split pair
  · rename_i e
    rw [e] at pair
    exact .stop pair
  · rename_i e
    exact (SplitterJoin.no_left v e).elim
  · rename_i e
    have more := SplitterJoin.valid_right v e
    rw [e] at pair
    exact .next pair (by rw [(ok a before).1];exact stage ok bits more.2)
termination_by b-a
decreasing_by omega

def transfer (z : Joined α) (k : ℕ) : Joined α × ℕ :=
  let l := append z.left (z.fresh.take k)
  (⟨l.1,z.fresh.drop k,z.right⟩,l.2+2*k+2)

theorem transfer_spec (z : Joined α) {k : ℕ} (le : k≤z.fresh.length) :
    let x := transfer z k
    x.1.rows=z.rows ∧ x.1.start=z.start+k ∧ x.1.stop=z.stop ∧
      2*k+x.2+x.1.saved≤z.saved+5 := by
  obtain ⟨eq,fee⟩ := append_spec z.left (z.fresh.take k)
  rw [List.length_take,min_eq_left le] at fee
  simp only [transfer,Joined.rows,Joined.start,Joined.stop,Joined.saved,eq,List.length_append,
    List.length_take,min_eq_left le,List.length_drop]
  refine ⟨?_,trivial,by omega,by omega⟩
  rw [List.append_assoc _ (List.take k _),List.take_append_drop]

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
