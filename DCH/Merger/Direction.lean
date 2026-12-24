module

public import DCH.Merger.Bridge
import Mathlib.Tactic

/-! The local bridge-direction classifier for two strictly separated chains.
The optional neighbors cover each end vertex and singleton input. -/

@[expose] public section

namespace DCH.Merger

open Set

structure Neighbors where
  prev : Option Point
  point : Point
  next : Option Point

structure Neighbors.Valid (N : Neighbors) (S : Finset Point) : Prop where
  vertex : N.point ∈ upperVertices S
  prev_ok : match N.prev with
    | some x => Adjacent (upperVertices S) x N.point
    | none => ∀ x ∈ upperVertices S, N.point.1 ≤ x.1
  next_ok : match N.next with
    | some x => Adjacent (upperVertices S) N.point x
    | none => ∀ x ∈ upperVertices S, x.1 ≤ N.point.1

noncomputable def Neighbors.belowRight (N : Neighbors) (s : ℝ) : Bool :=
  N.next.any fun q => decide (s < edgeSlope N.point q)

noncomputable def Neighbors.aboveLeft (N : Neighbors) (s : ℝ) : Bool :=
  N.prev.any fun q => decide (edgeSlope q N.point < s)

theorem Neighbors.Valid.support_of_tests {N : Neighbors} {S : Finset Point} (h : N.Valid S)
    (s : ℝ) (hl : N.aboveLeft s = false) (hr : N.belowRight s = false) :
    ∀ x ∈ S, dual N.point s ≤ dual x s := by
  intro x hx
  have hxc : x ∈ upperClosure (upperVertices S) := by
    rw [upperClosure_upperVertices]; exact subset_upperClosure _ hx
  apply dual_le_on_upperClosure _ _ hxc
  intro q hq
  rcases lt_trichotomy q.1 N.point.1 with h₁ | he | h₂
  · cases hp : N.prev with
    | none =>
      have hm := h.prev_ok
      rw [hp] at hm
      exact (h₁.not_ge (hm _ hq)).elim
    | some l =>
      have e := h.prev_ok
      rw [hp] at e
      have hs : s ≤ edgeSlope l N.point := by
        simpa [Neighbors.aboveLeft,hp] using hl
      apply (dual_le_left h₁ _).mpr
      apply hs.trans
      apply (dual_le_left h₁ _).mp
      rw [← dual_eq_slope e.2.2.1]
      exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support e q hq.1)
  · rw [upperVertex_x_injective hq h.vertex he]
  · cases hp : N.next with
    | none =>
      have hm := h.next_ok
      rw [hp] at hm
      exact (h₂.not_ge (hm _ hq)).elim
    | some r =>
      have e := h.next_ok
      rw [hp] at e
      have hs : edgeSlope N.point r ≤ s := by
        simpa [Neighbors.belowRight,hp] using hr
      apply (dual_le_right h₂ _).mpr
      apply le_trans _ hs
      apply (dual_le_right h₂ _).mp
      exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support e q hq.1)

inductive BridgeMove where
  | found | leftPrev | leftNext | rightPrev | rightNext
  deriving DecidableEq

/-- The number of neighbor reads, arithmetic operations and comparisons in this
decision is bounded by a constant independently of the chain sizes. -/
noncomputable def direction (U V : Neighbors) (z : ℝ) : BridgeMove :=
  let s := edgeSlope U.point V.point
  if U.aboveLeft s then .leftPrev
  else if V.belowRight s then .rightNext
  else if U.belowRight s then
    if V.aboveLeft s then
      match U.next, V.prev with
      | some u, some v =>
        if edgeHeight v V.point z ≤ edgeHeight U.point u z then .leftNext else .rightPrev
      | _, _ => .found
    else .leftNext
  else if V.aboveLeft s then .rightPrev else .found

def BridgeMove.Correct (m : BridgeMove) (U V : Finset Point)
    (p q a b : Point) : Prop := match m with
  | .found => BridgeContacts U V p q (edgeSlope p q)
  | .leftPrev => a.1 < p.1
  | .leftNext => p.1 < a.1
  | .rightPrev => b.1 < q.1
  | .rightNext => q.1 < b.1

/-- The local classifier either certifies its pair, or specifies a strict
direction toward *every* possible choice of true bridge contacts. -/
theorem separatedBridgeDirection {U V : Finset Point} {A B : Neighbors}
    (hA : A.Valid U) (hB : B.Valid V) {z : ℝ}
    (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    {a b : Point} {t : ℝ} (h : BridgeContacts U V a b t) :
    (direction A B z).Correct U V A.point B.point a b := by
  have sep : Separated U V := fun x hx y hy => (left x hx).trans (right y hy)
  have hp := upperVertices_subset _ hA.vertex
  have hq := upperVertices_subset _ hB.vertex
  unfold direction
  dsimp only
  split
  next h₁ =>
    cases he : A.prev with
    | none => simp [Neighbors.aboveLeft,he] at h₁
    | some l =>
      have e := hA.prev_ok
      rw [he] at e
      exact bridge_move_left_outer h sep e hq (by simpa [Neighbors.aboveLeft,he] using h₁)
  next h₁ =>
    split
    next h₂ =>
      cases he : B.next with
      | none => simp [Neighbors.belowRight,he] at h₂
      | some r =>
        have e := hB.next_ok
        rw [he] at e
        exact bridge_move_right_outer h sep hp e (by simpa [Neighbors.belowRight,he] using h₂)
    next h₂ =>
      split
      next h₃ =>
        cases heA : A.next with
        | none => simp [Neighbors.belowRight,heA] at h₃
        | some u =>
          have eA := hA.next_ok
          rw [heA] at eA
          have hs₃ : edgeSlope A.point B.point < edgeSlope A.point u := by
            simpa [Neighbors.belowRight,heA] using h₃
          split
          next h₄ =>
            cases heB : B.prev with
            | none => simp [Neighbors.aboveLeft,heB] at h₄
            | some v =>
              have eB := hB.prev_ok
              rw [heB] at eB
              have hs₄ : edgeSlope v B.point < edgeSlope A.point B.point := by
                simpa [Neighbors.aboveLeft,heB] using h₄
              have test := bridge_move_both_inner h eA eB left right (hs₄.trans hs₃)
              split at test
              next hz => simpa [hz,BridgeMove.Correct] using test
              next hz => simpa [hz,BridgeMove.Correct] using test
          next h₄ =>
            exact bridge_move_left_inner h sep eA hq
              (hB.support_of_tests _ (by simpa using h₄) (by simpa using h₂)) hs₃
      next h₃ =>
        have hsupport := hA.support_of_tests _ (by simpa using h₁) (by simpa using h₃)
        split
        next h₄ =>
          cases he : B.prev with
          | none => simp [Neighbors.aboveLeft,he] at h₄
          | some l =>
            have e := hB.prev_ok
            rw [he] at e
            exact bridge_move_right_inner h sep hp e hsupport (by simpa [Neighbors.aboveLeft,he] using h₄)
        next h₄ =>
          exact ⟨hp,hq,dual_eq_slope (sep _ hp _ hq),hsupport,
            hB.support_of_tests _ (by simpa using h₄) (by simpa using h₂)⟩

end DCH.Merger
