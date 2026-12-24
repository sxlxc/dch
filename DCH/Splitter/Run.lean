module

public import DCH.Splitter
import Mathlib.Tactic

/-! A resumable executable protected search. An invocation holds the colors
fixed until it either suspends at the saved bracket or returns a pivot. -/

@[expose] public section
namespace DCH.ProtectedSearch

inductive Outcome
  | found (i : ℕ)
  | suspended
  deriving DecidableEq

structure RunResult where
  outcome : Outcome
  lo : ℕ
  hi : ℕ
  /-- Number of one-color advances during this invocation. -/
  advances : ℕ

def RunResult.advance (r : RunResult) : RunResult := {r with advances := r.advances+1}

/-- The proof argument restricts entry to valid brackets; it is erased by
Lean. No fuel cap or timeout is imposed on the search. -/
def run {n : ℕ} (c : ProtectedColoring n) (lo hi : ℕ) (v : Valid c lo hi) : RunResult :=
  let j := pivot n lo hi
  match h : probe c.inspect j with
  | .found i => ⟨.found i,lo,hi,0⟩
  | .suspend => ⟨.suspended,lo,hi,0⟩
  | .left =>
    have hs := probe_spec v (pivot_spec v.ordered v.bounded).1 (pivot_spec v.ordered v.bounded).2.1
    have hv : lo < j ∧ Valid c lo (j-1) := by dsimp [j] at h; rw [h] at hs; exact hs
    (run c lo (j-1) hv.2).advance
  | .right =>
    have hs := probe_spec v (pivot_spec v.ordered v.bounded).1 (pivot_spec v.ordered v.bounded).2.1
    have hv : j < hi ∧ Valid c (j+1) hi := by dsimp [j] at h; rw [h] at hs; exact hs
    (run c (j+1) hi hv.2).advance
termination_by hi-lo
decreasing_by
  all_goals have hbounds := pivot_spec v.ordered v.bounded; dsimp [j] at *; omega

theorem run_correct {n lo hi moves pauses : ℕ} {c : ProtectedColoring n}
    (h : Pending c lo hi moves pauses) :
    let r := run c lo hi h.valid
    Pending c r.lo r.hi (moves+r.advances) pauses ∧
    match r.outcome with
    | .found i => probe c.inspect (pivot n r.lo r.hi) = .found i
    | .suspended => probe c.inspect (pivot n r.lo r.hi) = .suspend := by
  rw [run]
  split
  next i he => exact ⟨h,he⟩
  next he => exact ⟨h,he⟩
  next he =>
    have hs := h.left he
    obtain ⟨hr,ho⟩ := run_correct hs
    exact ⟨by simpa [RunResult.advance,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hr,ho⟩
  next he =>
    have hs := h.right he
    obtain ⟨hr,ho⟩ := run_correct hs
    exact ⟨by simpa [RunResult.advance,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hr,ho⟩
termination_by hi-lo
decreasing_by
  all_goals
    have hp := pivot_spec h.valid.ordered h.valid.bounded
    have hs := probe_spec h.valid hp.1 hp.2.1
    first | rw [show probe c.inspect (pivot n lo hi) = .left from by assumption] at hs
          | rw [show probe c.inspect (pivot n lo hi) = .right from by assumption] at hs
    obtain ⟨_,_⟩ := hs
    obtain ⟨_,_,_⟩ := hp
    omega

/-- The final run, including every earlier invocation, makes the claimed
number of color inspections. A suspended call certifies coverage and
its returned bracket is immediately valid under subsequent shrinkage. -/
theorem run_spec {n lo hi moves pauses : ℕ} {c : ProtectedColoring n}
    (h : Pending c lo hi moves pauses) :
    let r := run c lo hi h.valid
    match r.outcome with
    | .found i => c.Uncolored i ∧
        2*(moves+r.advances+pauses+1) ≤ 2*pauses+4*(min i (n+1-i)).log2+14
    | .suspended => (∀ i, ¬ c.Uncolored i) ∧ ∀ d, c.Shrinks d →
        Pending d r.lo r.hi (moves+r.advances) (pauses+1) := by
  obtain ⟨hr,ho⟩ := run_correct h
  dsimp only
  split
  next i he =>
    rw [he] at ho
    exact protectedSearchInspections hr ho
  next he =>
    rw [he] at ho
    have hp := pivot_spec hr.valid.ordered hr.valid.bounded
    have hs := probe_spec hr.valid hp.1 hp.2.1
    rw [ho] at hs
    exact ⟨hs, fun _ hm => hr.resume ho hm⟩

end DCH.ProtectedSearch
