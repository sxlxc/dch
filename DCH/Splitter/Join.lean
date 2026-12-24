module

public import DCH.Splitter.Interface
import Mathlib.Tactic

/-! The special join-split search of §6.2.3. Each rightward advance transfers
a previously fresh item to the left tree. A suspended call resumes from
that finger. No previously transferred item is scanned a second time. -/

@[expose] public section
namespace DCH.SplitterJoin
open ProtectedSearch

/-- `lo` is the number of elements already on the left, `stop` is its original
size plus the number of fresh elements. The index is a proof-level name for
the boundary between the left tree and the remaining deque. -/
structure Valid {n : ℕ} (c : ProtectedColoring n) (lo stop : ℕ) : Prop where
  bracket : ProtectedSearch.Valid c lo stop

theorem Valid.shrinks {n lo stop} {c d : ProtectedColoring n}
    (v : Valid c lo stop) (h : c.Shrinks d) : Valid d lo stop := ⟨v.bracket.shrinks h⟩

/-- In the nonterminal region the left item and its successor can be read
through the left extreme and the head of the fresh deque. -/
theorem no_left {n lo stop} {c : ProtectedColoring n} (v : Valid c lo stop) :
    probe c.inspect lo ≠ .left := by
  intro h
  have hs := probe_spec v.bracket (j := lo) le_rfl v.bracket.ordered
  rw [h] at hs
  exact (lt_irrefl lo) hs.1

theorem valid_right {n lo stop} {c : ProtectedColoring n} (v : Valid c lo stop)
    (h : probe c.inspect lo = .right) : lo < stop ∧ Valid c (lo+1) stop := by
  have hs := probe_spec v.bracket (j := lo) le_rfl v.bracket.ordered
  rw [h] at hs
  exact ⟨hs.1,⟨hs.2⟩⟩

structure Result where
  outcome : Outcome
  finger : ℕ
  transfers : ℕ

/-- The only permanent movement advances one fresh item. The remaining tail
of the fresh deque is transferred to the right tree only upon success. -/
def query {n : ℕ} (c : ProtectedColoring n) (lo stop : ℕ) (v : Valid c lo stop) : Result :=
  match he : probe c.inspect lo with
  | .found i => ⟨.found i,lo,0⟩
  | .suspend => ⟨.suspended,lo,0⟩
  | .left => False.elim (no_left v he)
  | .right =>
    let r := query c (lo+1) stop (valid_right v he).2
    {r with transfers := r.transfers+1}
termination_by stop-lo
decreasing_by have := (valid_right v he).1; omega

theorem query_correct {n lo stop} {c : ProtectedColoring n} (v : Valid c lo stop) :
    let r := query c lo stop v
    r.finger = lo + r.transfers ∧ r.finger ≤ stop ∧
    match r.outcome with
    | .found i => c.Uncolored i ∧ (i = r.finger ∨ i = r.finger+1)
    | .suspended => Valid c r.finger stop ∧ ∀ i, ¬ c.Uncolored i := by
  rw [query]
  have hp := probe_spec v.bracket (j := lo) le_rfl v.bracket.ordered
  split
  next i he => rw [he] at hp; exact ⟨rfl,v.bracket.ordered,hp⟩
  next he => rw [he] at hp; exact ⟨rfl,v.bracket.ordered,v,hp⟩
  next he => exact False.elim (no_left v he)
  next he =>
    obtain ⟨hh,hb,ho⟩ := query_correct (valid_right v he).2
    exact ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh,hb,ho⟩
termination_by stop-lo
decreasing_by
  have h := (valid_right v (show probe c.inspect lo = .right from by assumption)).1
  omega

/-- Start with red-only, both, and blue-only blocks in order, then shrink. -/
def coloring (l k r : ℕ) : ProtectedColoring (l+k+r) := ⟨⟨l+k,by omega⟩,⟨l,by omega⟩⟩

theorem init (l k r : ℕ) {c : ProtectedColoring (l+k+r)} (h : (coloring l k r).Shrinks c) :
    Valid c l (l+k) := by
  apply Valid.shrinks (c := coloring l k r) _ h
  exact ⟨⟨by omega,by omega,le_rfl,le_rfl⟩⟩

/-- A sequence of calls which have all suspended. The last index counts
every element moved to the left tree. -/
inductive Paused (l k r : ℕ) : ℕ → ℕ → ℕ → ProtectedColoring (l+k+r) → Prop
  | initial : Paused l k r l 0 0 (coloring l k r)
  | next {lo calls moved old c} (prev : Paused l k r lo calls moved old) (hm : old.Shrinks c)
      (v : Valid c lo (l+k)) (hs : (query c lo (l+k) v).outcome = .suspended) :
      Paused l k r (query c lo (l+k) v).finger (calls+1) (moved+(query c lo (l+k) v).transfers) c

theorem Paused.invariant {l k r lo calls moved c} (h : Paused l k r lo calls moved c) :
    lo = l+moved ∧ moved ≤ k ∧ Valid c lo (l+k) := by
  induction h with
  | initial => exact ⟨rfl,Nat.zero_le _,⟨⟨by omega,by omega,le_rfl,le_rfl⟩⟩⟩
  | next _ _ v hs prev =>
    obtain ⟨hlo,_,_⟩ := prev
    obtain ⟨he,hstop,hcov⟩ := query_correct v
    rw [hs] at hcov
    exact ⟨by omega,by omega,hcov.1⟩

/-- The k original fresh items pay for all transfers (left on the way to a
suspension, then right after success). Every call pays for at most one
terminal probe. Costs below count inspections and element insertions. -/
theorem join_split_accounting {l k r lo calls moved old} (h : Paused l k r lo calls moved old)
    {c : ProtectedColoring (l+k+r)} (hm : old.Shrinks c) :
    let v := h.invariant.2.2.shrinks hm
    let result := query c lo (l+k) v
    2*(moved + result.transfers + calls+1) +
      (moved + result.transfers + (l+k-result.finger)) ≤ 3*k + 2*(calls+1) := by
  obtain ⟨hl,_,_⟩ := h.invariant
  obtain ⟨hf,hb,_⟩ := query_correct (h.invariant.2.2.shrinks hm)
  dsimp only
  omega

end DCH.SplitterJoin
