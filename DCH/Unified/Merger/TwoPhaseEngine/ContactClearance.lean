module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactSupport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open DCH.Merger Overlay Set DisjointCoreWindow
open scoped Classical

variable {S T V : Finset Point} {H : Finset Shortcut}

/-- The old effective chord has strict clearance at every new crossing.
At equality, locality would make its interior contact an old supporting
edge, contradicting the vertex removed by the chord. -/
theorem crossing_clear (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (shrink : upperClosure T ⊆ upperClosure V)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure V))
    (ends : ∀ k ∈ H, k.left ∈ upperVertices V ∧ k.right ∈ upperVertices V ∧ k.effective V)
    (e : EdgeEquality S T H) : ∀ k ∈ H, e.point.2 < k.height e.point.1 := by
  have facing := (front_unchanged (fun k m => (cuts k m).shrink Subset.rfl shrink) e.inner).mp e.facing
  have mem : e.point ∈ upperClosure V := shrink ((isClosed_upperClosure T).closure_eq ▸ facing.1)
  intro k mk
  have le := (mem_clippedRegion.mp ((clipped_classification cuts e.inner).1.mpr mem)).2 k mk
  refine lt_of_le_of_ne le ?_
  intro eq
  obtain ⟨l,r,z,mz,high⟩ := ends k mk
  have col : e.point.1 ∈ k.extent (upperClosure V) := by
    change (e.point.1,k.height e.point.1) ∈ upperClosure V
    rwa [←eq,Prod.mk.eta]
  rw [k.extent_of_vertices l r] at col
  have miss (a : Point) (ma : a ∈ upperVertices V) : e.point ≠ a := by
    intro hit
    have p : e.point ∈ V := hit.symm ▸ upperVertices_subset _ ma
    exact no_partner_boundary (S:=V) (T:=S) (by rw [Finset.union_comm];exact gp) p
      (Finset.disjoint_left.mp dis.symm p) e.front
  have left : k.left.1 < e.point.1 := by
    refine lt_of_le_of_ne col.1 fun same => miss _ l (Prod.ext same.symm ?_)
    rw [eq,←same];simp [Shortcut.height]
  have right : e.point.1 < k.right.1 := by
    refine lt_of_le_of_ne col.2 fun same => miss _ r (Prod.ext same ?_)
    rw [eq,same,Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
    ring
  have top : e.point ∈ upperHull V := by
    refine ⟨subset_closure mem,fun interior => ?_⟩
    obtain ⟨_,above⟩ := interior_iff_roof.mp interior
    have roof : (e.point.1,roof (UpperChain V) e.point.1) ∈ upperClosure V :=
      closure_iff_roof.mpr ⟨(closure_iff_roof.mp mem).1,le_rfl⟩
    rw [eq] at above
    exact (cuts k mk e.point e.inner _ roof rfl above.le).elim
      (fun lt => lt.ne eq) (fun h => above.ne h.2.symm)
  have edge := adjacent_of_front l r
    (openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight left right eq))
    ⟨left,right⟩ top
  have inside := (strict_iff_inside l r mz).mp high
  exact inside.2.not_ge (edge.2.2.2 _ mz inside.1)

end DCH.Unified.Merger.TwoPhaseEngine.Contact
