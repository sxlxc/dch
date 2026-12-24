module

public import DCH.IntervalTree.Packing
import Mathlib.Tactic

/-! Searches among a multiway node's contiguous child spans. A binary
routing test uses the same key for point and chunk searches. Every child
has its own secondary slot, including terminal children. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Set

inductive Route (ν : Type*)
  | child (id : ν) (under : Layout ν)
  | cut (key : ℝ) (left right : Route ν)

namespace Route
variable {ν : Type*}

def layout : Route ν → Layout ν
  | .child u t => .slot u t
  | .cut k l r => .cut k l.layout r.layout

def keys : Route ν → Finset ℝ
  | .child _ _ => ∅
  | .cut k l r => insert k (l.keys ∪ r.keys)

def used (u : ν) : Layout ν → Prop
  | .stop => False
  | .slot v t => v = u ∨ used u t
  | .cut _ l r => used u l ∨ used u r

theorem canonical_used (t : Layout ν) (R : Range) {u : ν} (home : (t.canonical R).ret = some u) : used u t := by
  induction t with
  | stop => simp [Layout.canonical] at home
  | slot v t ih =>
    cases he : (t.canonical R).ret with
    | none => exact Or.inl (by simpa [Layout.canonical,he] using home)
    | some w =>
      obtain rfl : w = u := by simpa [Layout.canonical,he] using home
      exact Or.inr (ih he)
  | cut k l r il ir =>
    by_cases hl : R.hi < k
    · exact Or.inl (il (by simpa [Layout.canonical,hl] using home))
    · by_cases hr : (k : EReal) < R.lo
      · exact Or.inr (ir (by simpa [Layout.canonical,hl,hr] using home))
      · simp [Layout.canonical,hl,hr] at home

/-- Falling back to the node's own secondary entails that a separator is
inside the *closed* interval. This is the packing witness for that chunk. -/
theorem crosses_of_none (t : Route ν) (R : Range) (empty : (t.layout.canonical R).ret = none) :
    ∃ k ∈ t.keys, k ∈ R.points := by
  induction t with
  | child u t =>
    obtain ⟨v,hv⟩ := Layout.rooted_canonical R u t
    rw [show (Route.child u t).layout = Layout.slot u t from rfl,hv] at empty
    contradiction
  | cut k l r il ir =>
    by_cases hl : R.hi < k
    · obtain ⟨x,hx,hI⟩ := il (by simpa [layout,Layout.canonical,hl] using empty)
      exact ⟨x,by simp [keys,hx],hI⟩
    · by_cases hr : (k : EReal) < R.lo
      · obtain ⟨x,hx,hI⟩ := ir (by simpa [layout,Layout.canonical,hl,hr] using empty)
        exact ⟨x,by simp [keys,hx],hI⟩
      · exact ⟨k,by simp [keys],le_of_not_gt hr,le_of_not_gt hl⟩

theorem canonical_crosses (u : ν) (t : Route ν) (fresh : ¬ used u t.layout) (I : Range)
    (home : ((Layout.slot u t.layout).canonical I).ret = some u) : ∃ k ∈ t.keys, k ∈ I.points := by
  apply t.crosses_of_none
  cases he : (t.layout.canonical I).ret with
  | none => rfl
  | some w =>
    obtain rfl : w = u := by simpa [Layout.canonical,he] using home
    exact (fresh (canonical_used _ _ he)).elim

/-- The count on the node used by the secondary-cap proof now follows
from the canonical search itself, including equality at a separator. -/
theorem home_count (u : ν) (t : Route ν) (fresh : ¬ used u t.layout) (xs : List Chunk)
    (ordered : xs.Pairwise Before) (wide : ∀ c ∈ xs, c.range.lo < c.range.hi)
    (homes : ∀ c ∈ xs, ((Layout.slot u t.layout).canonical c.range).ret = some u) :
    xs.length ≤ 2*t.keys.card :=
  block_chunk_count _ ordered wide _ fun c hc => canonical_crosses u t fresh _ (homes c hc)

/-- Local effect of splitting an existing child at c and promoting its
separator into its parent's routing tree. Endpoints straddling c move to
the parent; otherwise a previously owned chunk moves to one split child. -/
theorem split_canonical (u v parent : ν) (c : ℝ) (l r : Layout ν) (I : Range)
    (distinct : ¬ used u l ∧ ¬ used u r)
    (home : ((Layout.slot u (.cut c l r)).canonical I).ret = some u) :
    ((Layout.slot parent (.cut c (.slot u l) (.slot v r))).canonical I).ret =
      some (if I.hi < c then u else if (c : EReal) < I.lo then v else parent) := by
  by_cases left : I.hi < c
  · cases e : (l.canonical I).ret with
    | none => simp [Layout.canonical,left,e]
    | some w =>
      obtain rfl : w = u := by simpa [Layout.canonical,left,e] using home
      exact (distinct.1 (canonical_used _ _ e)).elim
  · by_cases right : (c : EReal) < I.lo
    · cases e : (r.canonical I).ret with
      | none => simp [Layout.canonical,left,right,e]
      | some w =>
        obtain rfl : w = u := by simpa [Layout.canonical,left,right,e] using home
        exact (distinct.2 (canonical_used _ _ e)).elim
    · simp [Layout.canonical,left,right]

end Route
end DCH.IntervalTree
