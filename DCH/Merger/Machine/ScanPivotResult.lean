module

public import DCH.Merger.Machine.ScanPivotRound
import Mathlib.Tactic

/-! Carry the tested record through the entire protected search. The retained item is one of the ordinary color inspections on the terminating round. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open OracleArray ProtectedSearch Cslib.Algorithms.Lean
open scoped Classical
variable {n : ℕ} {c : ProtectedColoring n} {α : Type} {i : ℕ}

inductive Inspections (f : Oracle c) (row : ℕ → α) :
    State c → ℕ → Option α → Prop where
  | found {s : State c} {i : ℕ} {hit bound}
      (done : OracleArray.State.step f s=.found i hit bound) :
      Inspections f row s 1 (probed f.read row s)
  | stopped {s : State c} {h}
      (done : OracleArray.State.step f s=.pause h) :
      Inspections f row s 1 none
  | more {s t : State c} {inc small} {n : ℕ} {a : Option α}
      (again : OracleArray.State.step f s=.next t inc small)
      (tail : Inspections f row t n a) : Inspections f row s (n+1) a

def retain (row : ℕ → α) : OracleArray.State.Reply c → Option α
  | .split i _ => some (row i)
  | .pause .. => none

theorem inspected (f : Oracle c) (row : ℕ → α) (s : State c) :
    Inspections f row s (OracleArray.State.query f s).rounds
      (retain row (OracleArray.State.query f s).reply) := by
  rw [OracleArray.State.query]
  split
  · rename_i i hit bound eq
    have yes := step_retains s f row
    rw [eq,retained] at yes
    change Inspections f row s 1 (some (row i))
    rw [←yes]
    exact .found eq
  · exact .stopped (by assumption)
  · rename_i t inc small eq
    exact .more eq (inspected f row t)
termination_by s.width

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
