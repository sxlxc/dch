module

public import DCH.Merger.BridgePolarity
import Mathlib.Tactic

/-! # Approaching a bypass from the side of its old target

A search whose initial candidate and true contact both lie beyond an old
target stays on that side. The repaired union edge cannot cross a surviving
visible endpoint. For a deleted endpoint its neighboring target is protected
by the surviving opposite bridge endpoint and unchanged input links.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

namespace BypassTable

def Far (d : Bool) (t i : ℕ) : Prop := if d then t ≤ i else i ≤ t

theorem far_move {P : Finset Key} (sep : Separated P) {s t : ℕ} (member : (s,t) ∈ P)
    (d : Bool) (orient : if d then s < t else t < s) (w : Window) (g : ℕ)
    (cur : Far d t w.atIndex) (goal : Far d t g)
    (next : Bool) (towards : if next then w.atIndex < g else g < w.atIndex) :
    Far d t (w.move next (lookup P w.atIndex next)).atIndex := by
  cases h : lookup P w.atIndex next with
  | none =>
    cases d <;> cases next <;> simp_all [Far,Window.move] <;> omega
  | some j =>
    obtain ⟨entry,moves⟩ := lookup_mem h
    have different : (w.atIndex,j) ≠ (s,t) := by cases d <;> simp_all [Far] <;> grind
    have sides := sep _ entry _ member different
    dsimp only at sides
    cases d <;> cases next <;> simp_all [Far,Window.move] <;> split_ifs <;> omega

theorem far_departures {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    (jumps : Bypasses) (axis : Bool) {P : Finset Key} (table : jumps axis = lookup P)
    (sep : Separated P) {s t : ℕ} (member : (s,t) ∈ P)
    (forward : Bool) (orient : if forward then s < t else t < s)
    {gi gj : ℕ} {slope : ℝ} (goal : BridgeContacts U V (A.node gi).point (B.node gj).point slope)
    {fuel : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
    (init : Far forward t (if axis then st.right else st.left).atIndex)
    (beyond : Far forward t (if axis then gj else gi))
    {result : SearchResult} (run : bridgeLoop A B z jumps fuel st = some result) :
    ∀ i, (axis,i) ∈ result.departures → Far forward t i := by
  refine DirectedBypass.search_departures_invariant A B left right jumps axis goal valid
    (fun w => Far forward t w.atIndex) (Far forward t) init ?_ run
  intro w inv _ _ d towards
  rw [table]
  exact ⟨far_move sep member forward orient w _ inv beyond d towards,inv⟩

end BypassTable

/-- A visible surviving point to the left of the new edge's right endpoint
must already be at or before its left endpoint. -/
theorem surviving_left_barrier {C : Set Point} {g h v : Point}
    (edge : Adjacent C g h) (visible : v ∈ C) (before : v.1 < h.1) : v.1 ≤ g.1 :=
  le_of_not_gt fun passed => before.not_ge (edge.2.2.2 v visible passed)

theorem surviving_right_barrier {C : Set Point} {g h v : Point}
    (edge : Adjacent C g h) (visible : v ∈ C) (after : g.1 < v.1) : h.1 ≤ v.1 :=
  edge.2.2.2 v visible after

/-- When the old right contact was deleted, retain the old left contact
on the opposite hull and the unchanged input arc up to the replacement's
left neighbor. Any new left contact for a crossing beyond that neighbor
also lies beyond it. -/
theorem deleted_right_target_barrier {A A' B : Finset Point} {x r t g h : Point}
    (shrink : upperClosure A' ⊆ upperClosure A)
    (old : Adjacent (upperVertices (A ∪ B : Finset Point)) x r) (barrier : x ∈ B) (distinct : x ∉ A')
    (target : t.1 ≤ r.1) (after : x.1 < h.1)
    (fresh : Adjacent (upperVertices (A' ∪ B : Finset Point)) g h) (input : g ∈ A')
    (links : ∀ a ∈ A', a.1 ∈ Ioo x.1 t.1 → ∃ n : Neighbors, n.point = a ∧ n.Valid A ∧ n.Valid A') :
    t.1 ≤ g.1 := by
  have vx := upperVertex_persists (upperClosure_union_mono shrink (Subset.rfl : upperClosure B ⊆ upperClosure B))
    old.1 (Finset.mem_union_right _ barrier)
  have low := surviving_left_barrier fresh vx after
  have strict : x.1 < g.1 := lt_of_le_of_ne low (fun eq =>
    distinct ((upperVertex_x_injective vx fresh.1 eq).symm ▸ input))
  by_contra! early
  obtain ⟨n,eq,a,b⟩ := links g input ⟨strict,early⟩
  have vis := (unchanged_neighbors_visibility a b (B := B)).mpr (eq ▸ fresh.1)
  exact (early.trans_le target).not_ge (old.2.2.2 g (eq ▸ vis) strict)

theorem deleted_left_target_barrier {A A' B : Finset Point} {r x t h g : Point}
    (shrink : upperClosure A' ⊆ upperClosure A)
    (old : Adjacent (upperVertices (A ∪ B : Finset Point)) r x) (barrier : x ∈ B) (distinct : x ∉ A')
    (target : r.1 ≤ t.1) (before : h.1 < x.1)
    (fresh : Adjacent (upperVertices (A' ∪ B : Finset Point)) h g) (input : g ∈ A')
    (links : ∀ a ∈ A', a.1 ∈ Ioo t.1 x.1 → ∃ n : Neighbors, n.point = a ∧ n.Valid A ∧ n.Valid A') :
    g.1 ≤ t.1 := by
  have vx := upperVertex_persists (upperClosure_union_mono shrink (Subset.rfl : upperClosure B ⊆ upperClosure B))
    old.2.1 (Finset.mem_union_right _ barrier)
  have high := surviving_right_barrier fresh vx before
  have strict : g.1 < x.1 := lt_of_le_of_ne high (fun eq =>
    distinct ((upperVertex_x_injective fresh.2.1 vx eq) ▸ input))
  by_contra! late
  obtain ⟨n,eq,a,b⟩ := links g input ⟨late,strict⟩
  have vis := (unchanged_neighbors_visibility a b (B := B)).mpr (eq ▸ fresh.2.1)
  exact strict.not_ge (old.2.2.2 g (eq ▸ vis) (target.trans_lt late))

end DCH.Merger
