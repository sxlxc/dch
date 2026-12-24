module

public import DCH.Merger.StreakCuts
import Mathlib.Tactic

/-! The unbounded streaks of §4.6. A vertical ray at an interior extreme
of the shorter inner chain forces the last selected extent to reach that
column. Further outer vertices can be shortened up to the physical end. -/

@[expose] public section
noncomputable section
namespace DCH
open Set Merger
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "B" => clippedRegion (upperClosure T) H

namespace PointCertificate

theorem last_extent {Q : Finset C} (maximal : Maximal Q) (p : C) (member : p ∈ Q)
    (last : ∀ d ∈ Q, d.origin.1 ≤ p.origin.1) {v : Point} (vertex : v ∈ upperVertices S)
    (atEnd : ∀ u ∈ S, u.1 ≤ v.1) (inside : v ∈ interior B) : v.1 ≤ p.right.1 := by
  obtain ⟨c,hc⟩ := exists_at vertex inside
  have endp := c.rays.rightEdge
  have vertical : c.rays.toRight = none := by
    cases eq : c.rays.toRight with
    | none => rfl
    | some slope =>
      rw [eq] at endp
      obtain ⟨q,hq,lt,_⟩ := endp.1
      exact ((hc ▸ lt).not_ge (atEnd q hq)).elim
  have lc : c.left.1 = v.1 := by simp [left,VertexRays.leftPoint,vertical,hc]
  obtain ⟨d,hd,x,xc,xd⟩ := maximal.2 c
  have bound : v.1 ≤ d.right.1 := lc ▸ xc.1.trans xd.2
  rcases eq_or_ne d p with rfl | ne
  · exact bound
  · have lt := lt_of_le_of_ne (last d hd) (distinct_x maximal.1 hd member ne)
    exact bound.trans (d.right_exit_mono p lt)

theorem first_extent {Q : Finset C} (maximal : Maximal Q) (p : C) (member : p ∈ Q)
    (first : ∀ d ∈ Q, p.origin.1 ≤ d.origin.1) {v : Point} (vertex : v ∈ upperVertices S)
    (atEnd : ∀ u ∈ S, v.1 ≤ u.1) (inside : v ∈ interior B) : p.left.1 ≤ v.1 := by
  obtain ⟨c,hc⟩ := exists_at vertex inside
  have endp := c.rays.leftEdge
  have vertical : c.rays.toLeft = none := by
    cases eq : c.rays.toLeft with
    | none => rfl
    | some slope =>
      rw [eq] at endp
      obtain ⟨q,hq,lt,_⟩ := endp.1
      exact ((hc ▸ lt).not_ge (atEnd q hq)).elim
  have rc : c.right.1 = v.1 := by simp [right,VertexRays.rightPoint,vertical,hc]
  obtain ⟨d,hd,x,xc,xd⟩ := maximal.2 c
  have bound : d.left.1 ≤ v.1 := rc ▸ xd.1.trans xc.2
  rcases eq_or_ne p d with rfl | ne
  · exact bound
  · have lt := lt_of_le_of_ne (first d hd) (distinct_x maximal.1 member hd ne)
    exact (p.left_exit_mono d lt).trans bound

theorem right_exit_support (c : C) {q : Point} (mem : q ∈ upperClosure S)
    (same : q.1 = c.right.1) : q.2 ≤ c.right.2 := by
  have support := c.rays.leftEdge
  cases s : c.rays.toLeft with
  | none =>
    simp only [right,VertexRays.rightPoint,s] at same ⊢
    have eq : (c.origin.1,q.2) = q := Prod.ext same.symm rfl
    have high := upperVertex_top c.rays.vertex (eq ▸ mem)
    linarith [c.rightPos]
  | some t =>
    rw [s] at support
    have h := dual_le_on_upperClosure support.2 q mem
    simp only [right,VertexRays.rightPoint,s] at same ⊢
    simp only [dual,same] at h
    linarith

theorem left_exit_support (c : C) {q : Point} (mem : q ∈ upperClosure S)
    (same : q.1 = c.left.1) : q.2 ≤ c.left.2 := by
  have support := c.rays.rightEdge
  cases s : c.rays.toRight with
  | none =>
    simp only [left,VertexRays.leftPoint,s] at same ⊢
    have eq : (c.origin.1,q.2) = q := Prod.ext same.symm rfl
    have high := upperVertex_top c.rays.vertex (eq ▸ mem)
    linarith [c.leftPos]
  | some t =>
    rw [s] at support
    have h := dual_le_on_upperClosure support.2 q mem
    simp only [left,VertexRays.leftPoint,s] at same ⊢
    simp only [dual,same] at h
    linarith

theorem last_slab {Q : Finset C} (maximal : Maximal Q) (p : C) (member : p ∈ Q)
    (last : ∀ d ∈ Q, d.origin.1 ≤ p.origin.1) {v : Point} (vertex : v ∈ upperVertices S)
    (atEnd : ∀ u ∈ S, u.1 ≤ v.1) (inside : v ∈ interior B) (b : Point) (front : b ∈ frontier B) :
    Nonempty (SlabWitness S T H p.right b) :=
  ⟨.pastRight _ _ p.rightExit front
    (fun u hu => (atEnd u hu).trans (last_extent maximal p member last vertex atEnd inside))
    (fun _ h => p.right_exit_support h)⟩

theorem first_slab {Q : Finset C} (maximal : Maximal Q) (p : C) (member : p ∈ Q)
    (first : ∀ d ∈ Q, p.origin.1 ≤ d.origin.1) {v : Point} (vertex : v ∈ upperVertices S)
    (atEnd : ∀ u ∈ S, v.1 ≤ u.1) (inside : v ∈ interior B) (a : Point) (front : a ∈ frontier B) :
    Nonempty (SlabWitness S T H a p.left) :=
  ⟨.pastLeft _ _ front p.leftExit
    (fun u hu => (first_extent maximal p member first vertex atEnd inside).trans (atEnd u hu))
    (fun _ h => p.left_exit_support h)⟩

end PointCertificate
end DCH
