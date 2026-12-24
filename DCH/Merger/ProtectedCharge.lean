module

public import DCH.Merger.BypassTable
import Mathlib.Tactic

/-! # Credit for a bridge search entering a protected old arc

On the updated chain the true contact cannot occupy an old hidden
input whose incident links survived. On the other chain a departure
after a bypass overshoot is visible between the new contact and the old
surviving target. Both conclusions use the executed directional trace.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

namespace DirectedBypass
variable {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
variable {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
variable (jumps : Bypasses) (axis : Bool) (b : DirectedBypass (jumps axis))
variable {gi gj : ℕ} {t : ℝ} (goal : BridgeContacts U V (A.node gi).point (B.node gj).point t)
variable {fuel : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
variable (initial : b.Protected (if axis then st.right else st.left) (if axis then gj else gi))
variable {result : SearchResult} (run : bridgeLoop A B z jumps fuel st = some result)

def openArc {jump : ℕ → Bool → Option ℕ} (b : DirectedBypass jump) (i : ℕ) :=
  if b.forward then b.start < i ∧ i < b.stop else b.stop < i ∧ i < b.start

include left right goal valid initial run

private theorem entry {i : ℕ} (depart : (axis,i) ∈ result.departures) (within : b.openArc i) :
    b.openArc (if axis then gj else gi) ∧
      (if b.forward then (if axis then gj else gi) < i else i < (if axis then gj else gi)) := by
  have actual := b.departures_after_contact A B left right jumps axis goal valid initial run i depart within
  cases e : b.forward <;> simp_all [openArc] <;> omega

/-- A run from the equality side never departs from an old hidden input of
the edited chain protected by the strict old arc. Unchanged incident links
suffice even when the jump target is the neighbor of the removed endpoint. -/
theorem edited_arc_skipped {Aold Anew T : Finset Point} {lo hi : Point}
    (view : ℕ → Neighbors)
    (oldEdge : Adjacent (upperVertices (Aold ∪ T : Finset Point)) lo hi)
    (arc : ∀ j, b.openArc j → (view j).Valid Aold ∧ (view j).Valid Anew ∧
      (view j).point.1 ∈ Ioo lo.1 hi.1)
    (contact : (view (if axis then gj else gi)).point ∈ upperVertices (Anew ∪ T : Finset Point)) :
    ∀ i, (axis,i) ∈ result.departures → ¬ b.openArc i := by
  intro i moved interior
  have encl := (entry A B left right jumps axis b goal valid initial run moved interior).1
  obtain ⟨former,now,l,r⟩ := arc _ encl
  have visible := (unchanged_neighbors_visibility former now).mpr contact
  exact r.not_ge (oldEdge.2.2.2 _ visible l)

/-- On the unedited chain an overshoot in the return walk releases the
hidden-to-visible unit for every departure in the protected arc. The
target is an old union vertex, and its visibility after shrinkage follows
from the update. -/
theorem unedited_arc_credit {S T T' Q Q' : Finset Point} {x y : Point} (csp : ℕ)
    (view : ℕ → Point) (shrinks : upperClosure T' ⊆ upperClosure T)
    (old : Adjacent (upperVertices (S ∪ T : Finset Point)) x y)
    (target : view b.stop ∈ upperVertices (S ∪ T : Finset Point)) (targetInput : view b.stop ∈ S)
    (contact : view (if axis then gj else gi) ∈ upperVertices (S ∪ T' : Finset Point))
    (arc : ∀ j, b.openArc j → view j ∈ upperVertices S)
    (index : ∀ i j, i < j → (b.openArc i ∨ i = b.start ∨ i = b.stop) →
      (b.openArc j ∨ j = b.start ∨ j = b.stop) → (view i).1 < (view j).1)
    (encl : ∀ i, (b.openArc i ∨ i = b.stop) → (view i).1 ∈ Icc x.1 y.1)
    (outer : ∀ q ∈ upperClosure T, q.1 ∈ Icc (min (view b.start).1 (view b.stop).1)
      (max (view b.start).1 (view b.stop).1) → q ∈ upperClosure S) :
    ∀ i, (axis,i) ∈ result.departures → b.openArc i →
      (phase S T' Q' (view i)).credit csp + 1 = (phase S T Q (view i)).credit csp := by
  intro i moved inside
  let g := if axis then gj else gi
  obtain ⟨gin,side⟩ := entry A B left right jumps axis b goal valid initial run moved inside
  change b.openArc g at gin
  change (if b.forward then g < i else i < g) at side
  have kept := upperVertex_persists (upperClosure_union_mono Subset.rfl shrinks) target
    (Finset.mem_union_left T' targetInput)
  have val := arc i inside
  have gmem : view g ∈ S := upperVertices_subset _ (arc g gin)
  have proper (j : ℕ) (hj : b.openArc j) :
      (view j).1 ∈ Ioo (min (view b.start).1 (view b.stop).1) (max (view b.start).1 (view b.stop).1) := by
    cases f : b.forward <;> simp [openArc,f] at hj
    · exact ⟨(min_le_right ..).trans_lt (index _ _ hj.1 (by simp) (Or.inl (by simpa [openArc,f] using hj))),
        (index _ _ hj.2 (Or.inl (by simpa [openArc,f] using hj)) (by simp)).trans_le (le_max_left ..)⟩
    · exact ⟨(min_le_left ..).trans_lt (index _ _ hj.1 (by simp) (Or.inl (by simpa [openArc,f] using hj))),
        (index _ _ hj.2 (Or.inl (by simpa [openArc,f] using hj)) (by simp)).trans_le (le_max_right ..)⟩
  have ex := encl g (.inl gin)
  have ey := encl b.stop (.inr rfl)
  have ginside := proper g gin
  have localOut {q : Point} (hq : q ∈ upperClosure T) (between : q.1 ∈ Icc (min (view g).1 (view b.stop).1)
      (max (view g).1 (view b.stop).1)) : q ∈ upperClosure S :=
    outer q hq ⟨(le_min ginside.1.le (min_le_right ..)).trans between.1,
      between.2.trans (max_le ginside.2.le (le_max_right ..))⟩
  have targetOrd := inside
  cases f : b.forward <;> simp [openArc,f] at targetOrd side
  · have ig := index _ _ side (.inl inside) (.inl gin)
    have ti := index _ _ targetOrd.1 (by simp) (.inl inside)
    exact bridge_arc_credit csp shrinks old ⟨ey.1,ex.2⟩ kept targetInput contact gmem val ti ig (fun q hq hx =>
        localOut hq ⟨(min_le_right ..).trans hx.1,hx.2.trans (le_max_left ..)⟩)
  · have gi' := index _ _ side (.inl gin) (.inl inside)
    have it := index _ _ targetOrd.2 (.inl inside) (by simp)
    exact bridge_arc_credit csp shrinks old ⟨ex.1,ey.2⟩ contact gmem kept targetInput val gi' it (fun q hq hx =>
        localOut hq ⟨(min_le_left ..).trans hx.1,hx.2.trans (le_max_right ..)⟩)

end DirectedBypass
end DCH.Merger
