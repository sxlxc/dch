module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorHop
import Mathlib.Tactic

/-! A jump across a run clipped by one shortcut crosses a vertex of the
clipped chain. This uses the endpoint of the *current* extent. A borrowed
guard need not be an original defining tip, or even be uncovered. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

open Set ApplyShortcuts

/-- Abscissa measured in the direction of the walk. -/
def along (east : Bool) (z : Point) := if east then z.1 else -z.1

variable {T : Finset Point} {H : Finset Shortcut} {k : Shortcut} {q g : Point}

private theorem actualExtent (hit : k ∈ H)
    (sep : (↑H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    {x : ℝ} (inside : x ∈ k.extent (upperClosure T)) :
    ∃ l r, k.extent (upperClosure T) = Icc l r := by
  rw [←k.extent_survives hit sep] at inside ⊢
  have same : k.extent (clippedRegion (upperClosure T) H) =
      lineDomain (clippedRegion (upperClosure T) H) (edgeSlope k.left k.right)
        (k.left.2-edgeSlope k.left k.right*k.left.1) := by
    ext x
    change (x,k.height x) ∈ clippedRegion (upperClosure T) H ↔ _
    rw [k.height_as_affine]
    rfl
  rw [same] at inside ⊢
  cases k.face (T:=T) hit with
  | missing no => rw [no] at inside; contradiction
  | point x one => exact ⟨x,x,one.trans (by rw [Icc_self])⟩
  | edge e _ _ dom => exact ⟨_,_,dom⟩

private theorem strict (vert : g ∈ upperVertices T)
    {l r : ℝ} (left : l ∈ k.extent (upperClosure T)) (right : r ∈ k.extent (upperClosure T))
    (a : l < g.1) (b : g.1 < r) : k.height g.1 < g.2 := by
  have high := upperVertex_strictly_above_chord (a:=facePoint k l) (b:=facePoint k r)
    vert left right a b
  refine lt_of_le_of_lt ?_ high
  rw [k.height_as_affine]
  exact edgeHeight_ge_in_slab (a.trans b) (k.height_as_affine _).symm.le
    (k.height_as_affine _).symm.le ⟨a.le,b.le⟩

theorem landmark (hit : k ∈ H)
    (sep : (↑H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (input : q ∈ upperVertices T) (cut : k.height q.1 < q.2)
    (guard : g ∈ upperVertices T) (free : g.2 ≤ k.height g.1)
    {east : Bool} (ord : along east q < along east g) :
    ∃ z ∈ ClippedChain T H, along east q ≤ along east z ∧ along east z ≤ along east g := by
  have inside : q.1 ∈ k.extent (upperClosure T) := by
    obtain ⟨y,hy,mem⟩ := input.1
    exact ⟨y,cut.le.trans hy,mem⟩
  obtain ⟨l,r,dom⟩ := actualExtent hit sep inside
  have pos : l ≤ q.1 ∧ q.1 ≤ r := by rw [dom] at inside; exact inside
  have corner (x : ℝ) (last : x = l ∨ x = r) : facePoint k x ∈ ClippedChain T H :=
    extent_end (fun _ m => (mem_clippedRegion.mp m).2 k hit)
      ((k.extent_survives hit sep).trans dom) (pos.1.trans pos.2) last
  cases east
  · have le : g.1 < q.1 := neg_lt_neg_iff.mp ord
    have left : g.1 ≤ l :=
      le_of_not_gt fun bad => free.not_gt (strict guard
        (show l ∈ k.extent (upperClosure T) by rw [dom];exact ⟨le_rfl,pos.1.trans pos.2⟩)
        inside bad le)
    exact ⟨_,corner l (.inl rfl),neg_le_neg pos.1,neg_le_neg left⟩
  have right : r ≤ g.1 :=
    le_of_not_gt fun bad => free.not_gt (strict guard inside
      (show r ∈ k.extent (upperClosure T) by rw [dom];exact ⟨pos.1.trans pos.2,le_rfl⟩)
      ord bad)
  exact ⟨_,corner r (.inr rfl),pos.2,right⟩

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
