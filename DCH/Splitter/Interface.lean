module

public import DCH.Splitter.Run
public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! The open/closed splitter interface (§6.2.2). A successful split exposes
the same pivot identity at both child endpoints. A closed state retains the
current bracket and the two color bounds required of the next query. -/

@[expose] public section
namespace DCH

inductive SplitterMode | opened | closed

/-- Ordered logical state of an open or suspended splitter. -/
structure SplitterSpec (α : Type*) [LinearOrder α] (mode : SplitterMode) where
  items : List α
  sorted : items.Pairwise (· < ·)
  cursor : match mode with
    | .opened => Unit
    | .closed => ProtectedColoring items.length × ℕ × ℕ
  valid : match mode, cursor with
    | .opened, _ => True
    | .closed, (c,lo,hi) => ProtectedSearch.Valid c lo hi

namespace SplitterSpec
open SplitterMode ProtectedSearch
variable {α : Type*} [LinearOrder α]

def build (xs : List α) (h : xs.Pairwise (· < ·)) : SplitterSpec α .opened := ⟨xs,h,(),True.intro⟩
def minimum {m} (s : SplitterSpec α m) (h : s.items ≠ []) := s.items.head h
def maximum {m} (s : SplitterSpec α m) (h : s.items ≠ []) := s.items.getLast h

def extendLeft (s : SplitterSpec α .opened) (x : α) (h : ∀ a ∈ s.items, x < a) :
    SplitterSpec α .opened := build (x::s.items) (List.pairwise_cons.mpr ⟨h,s.sorted⟩)
def extendRight (s : SplitterSpec α .opened) (x : α) (h : ∀ a ∈ s.items, a < x) :
    SplitterSpec α .opened := build (s.items++[x]) (by simpa [List.pairwise_append,s.sorted] using h)

def deleteMin (s : SplitterSpec α .opened) (h : s.items ≠ []) : α × SplitterSpec α .opened :=
  (s.minimum h, build s.items.tail (s.sorted.sublist s.items.tail_sublist))
def deleteMax (s : SplitterSpec α .opened) (h : s.items ≠ []) : α × SplitterSpec α .opened :=
  (s.maximum h, build s.items.dropLast (s.sorted.sublist s.items.dropLast_sublist))

/-- Initializing a closed state works for every legal red prefix and blue suffix. -/
def start (xs : List α) (hs : xs.Pairwise (· < ·)) (c : ProtectedColoring xs.length) :
    SplitterSpec α .closed :=
  ⟨xs,hs,(c,0,xs.length),⟨Nat.zero_le _,le_rfl,Nat.zero_le _,Nat.le_of_lt_succ c.redEnd.isLt⟩⟩

def close (s : SplitterSpec α .opened) (_h : s.items ≠ []) : SplitterSpec α .closed :=
  start s.items s.sorted ⟨⟨s.items.length,Nat.lt_succ_self _⟩,0⟩

/-- Left, fresh, and right blocks receive respectively red-only, both, and
blue-only. The two input open handles are consumed by the operation. -/
def join (a b : SplitterSpec α .opened) (fresh : List α)
    (hs : (a.items++fresh++b.items).Pairwise (· < ·)) : SplitterSpec α .closed :=
  start _ hs ⟨⟨a.items.length+fresh.length,by simp⟩,⟨a.items.length,by simp⟩⟩

theorem join_colors (a b : SplitterSpec α .opened) (fresh : List α)
    (hs : (a.items++fresh++b.items).Pairwise (· < ·)) (i : ℕ) :
    ((join a b fresh hs).cursor.1.inspect i) =
      (decide (i ≤ a.items.length+fresh.length), decide (a.items.length < i)) := rfl

structure SplitResult (α : Type*) [LinearOrder α] where
  partLeft : SplitterSpec α .opened
  pivot : α
  partRight : SplitterSpec α .opened

/-- Convert a legal one-based search result to the two inclusive children. -/
def parts (s : SplitterSpec α .closed) (i : ℕ) (h : 0 < i ∧ i ≤ s.items.length) : SplitResult α :=
  ⟨build (s.items.take i) (s.sorted.sublist (List.take_sublist ..)),
    s.items[i-1]'(by omega),build (s.items.drop (i-1)) (s.sorted.sublist (List.drop_sublist ..))⟩

theorem parts_share_pivot (s : SplitterSpec α .closed) (i : ℕ) (h : 0 < i ∧ i ≤ s.items.length) :
    let p := parts s i h
    p.partLeft.items.getLast? = some p.pivot ∧ p.partRight.items.head? = some p.pivot := by
  have hin : i-1 < s.items.length := by omega
  simp [parts,build,List.getLast?_take,List.head?_drop,Nat.ne_of_gt h.1,
    List.getElem?_eq_getElem hin]

inductive Reply (α : Type*) [LinearOrder α]
  | split (result : SplitResult α)
  | suspended (next : SplitterSpec α .closed)

theorem runAnswer {n lo hi} {c : ProtectedColoring n} (h : Valid c lo hi)
    (i : ℕ) (he : (run c lo hi h).outcome = .found i) : c.Uncolored i := by
  rw [run] at he
  split at he
  next j hq =>
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    rw [hq] at hs
    exact (Outcome.found.inj he) ▸ hs.1
  next => contradiction
  next hq =>
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    rw [hq] at hs
    exact runAnswer hs.2 i he
  next hq =>
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    rw [hq] at hs
    exact runAnswer hs.2 i he
termination_by hi-lo
decreasing_by
  all_goals
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    first | rw [show probe c.inspect (pivot n lo hi) = .left from by assumption] at hs
          | rw [show probe c.inspect (pivot n lo hi) = .right from by assumption] at hs
    obtain ⟨_,_⟩ := hs
    obtain ⟨_,_,_⟩ := hp
    omega

theorem runSuspended {n lo hi} {c : ProtectedColoring n} (h : Valid c lo hi)
    (he : (run c lo hi h).outcome = .suspended) :
    Valid c (run c lo hi h).lo (run c lo hi h).hi ∧ ∀ i, ¬ c.Uncolored i := by
  rw [run] at he ⊢
  split at he
  next i => contradiction
  next hq =>
    simp
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    rw [hq] at hs
    exact ⟨h,hs⟩
  next hq =>
    simp
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    rw [hq] at hs
    exact runSuspended hs.2 he
  next hq =>
    simp
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    rw [hq] at hs
    exact runSuspended hs.2 he
termination_by hi-lo
decreasing_by
  all_goals
    have hp := pivot_spec h.ordered h.bounded
    have hs := probe_spec h hp.1 hp.2.1
    first | rw [show probe c.inspect (pivot n lo hi) = .left from by assumption] at hs
          | rw [show probe c.inspect (pivot n lo hi) = .right from by assumption] at hs
    obtain ⟨_,_⟩ := hs
    obtain ⟨_,_,_⟩ := hp
    omega

/-- Query under a new shrinking coloring, return the pivot or retain the
search bracket for reuse. The second output counts actual color inspections. -/
def query (s : SplitterSpec α .closed) (c : ProtectedColoring s.items.length)
    (hm : s.cursor.1.Shrinks c) : Reply α × ℕ :=
  let h := s.valid.shrinks hm
  let r := run c s.cursor.2.1 s.cursor.2.2 h
  match he : r.outcome with
  | .found i =>
    (.split (parts s i (runAnswer h i he).real),2*(r.advances+1))
  | .suspended =>
    (.suspended ⟨s.items,s.sorted,(c,r.lo,r.hi),(runSuspended h he).1⟩,2*(r.advances+1))

theorem query_found (s : SplitterSpec α .closed) (c : ProtectedColoring s.items.length)
    (hm : s.cursor.1.Shrinks c) (i : ℕ)
    (he : (run c s.cursor.2.1 s.cursor.2.2 (s.valid.shrinks hm)).outcome = .found i) :
    (query s c hm).1 = .split (parts s i (runAnswer _ _ he).real) := by
  simp only [query]
  split
  next j hj =>
    have eq := Outcome.found.inj (hj.symm.trans he)
    subst i
    rfl
  next hj => cases hj.symm.trans he

theorem query_covered (s : SplitterSpec α .closed) (c : ProtectedColoring s.items.length)
    (hm : s.cursor.1.Shrinks c)
    (he : (run c s.cursor.2.1 s.cursor.2.2 (s.valid.shrinks hm)).outcome = .suspended) :
    ∃ next, (query s c hm).1 = .suspended next ∧ next.items = s.items ∧ ∀ i, ¬ c.Uncolored i := by
  simp only [query]
  split
  next i hj => cases hj.symm.trans he
  next hj => exact ⟨_,rfl,rfl,(runSuspended (s.valid.shrinks hm) he).2⟩

theorem query_semantics (s : SplitterSpec α .closed) (c : ProtectedColoring s.items.length)
    (hm : s.cursor.1.Shrinks c) :
    match (query s c hm).1 with
    | .suspended next => next.items = s.items ∧ ∀ i, ¬ c.Uncolored i
    | .split p => ∃ i, c.Uncolored i ∧ p.partLeft.items = s.items.take i ∧
      p.partRight.items = s.items.drop (i-1) ∧ p.partLeft.items.getLast? = some p.pivot ∧
      p.partRight.items.head? = some p.pivot := by
  cases he : (run c s.cursor.2.1 s.cursor.2.2 (s.valid.shrinks hm)).outcome with
  | found i =>
    have h := runAnswer (s.valid.shrinks hm) i he
    rw [query_found _ _ _ _ he]
    exact ⟨i,h,rfl,rfl,parts_share_pivot s i h.real⟩
  | suspended =>
    obtain ⟨next,hn,hc⟩ := query_covered _ _ _ he
    rw [hn]
    exact hc

end SplitterSpec
end DCH
