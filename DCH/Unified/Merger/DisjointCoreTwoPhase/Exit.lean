module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Ray
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp DisjointCoreCreate.Anchors
namespace Scan

def ahead (back : Bool) (origin x : Point) :=
  if back then x.1 ≤ origin.1 else origin.1 ≤ x.1

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {t : Params} {d : Line} {back : Bool} {x : Point}

theorem exit_unique (edge : Adjacent (upperVertices S) (d.a.eval t) (d.b.eval t))
    (origin : (endpoint back d.a d.b).eval t = c.origin)
    (direction : ahead back c.origin x) (onLine : orientReal (d.a.eval t) (d.b.eval t) x = 0)
    (front : x ∈ frontier (clippedRegion (upperClosure T) G)) :
    x = if back then c.left else c.right := by
  obtain ⟨_,_,_,_,_,lf,_,rf⟩ := c.rays.exits c.inside
  unfold orientReal at onLine
  cases back
  · change (d.b.eval t) = c.origin at origin
    rw [origin] at edge onLine
    let w := x.1 - c.origin.1
    have nonneg : 0 ≤ w := sub_nonneg.mpr direction
    have point : c.rays.rightPoint w = x := by
      simp only [VertexRays.rightPoint,c.rays.left_of_adjacent edge,edgeSlope,w]
      refine Prod.ext (by simp) ?_
      dsimp only
      field_simp [(sub_pos.mpr edge.2.2.1).ne']
      linear_combination -onLine
    rw [← point] at front ⊢
    rw [((rf w nonneg).mp front).trans ((rf _ c.rightPos.le).mp c.rightExit).symm]
    rfl
  change (d.a.eval t) = c.origin at origin
  rw [origin] at edge onLine
  let w := c.origin.1 - x.1
  have nonneg : 0 ≤ w := sub_nonneg.mpr direction
  have point : c.rays.leftPoint w = x := by
    simp only [VertexRays.leftPoint,c.rays.right_of_adjacent edge,edgeSlope,w]
    refine Prod.ext (by simp) ?_
    dsimp only
    field_simp [(sub_pos.mpr edge.2.2.1).ne']
    linear_combination -onLine
  rw [← point] at front ⊢
  rw [((lf w nonneg).mp front).trans ((lf _ c.leftPos.le).mp c.leftExit).symm]
  rfl

def segmentAt (a b : Point) (w : ℝ) : Point :=
  ((1-w)*a.1+w*b.1,(1-w)*a.2+w*b.2)

theorem straddle {p q a b : Point}
    (sign : (0 < orientReal p q a ∧ orientReal p q b ≤ 0) ∨
      (orientReal p q a ≤ 0 ∧ 0 < orientReal p q b)) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, orientReal p q (segmentAt a b w) = 0 := by
  have aux (u v : ℝ) (h : (0 < u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 < v)) :
      ∃ w ∈ Set.Icc (0:ℝ) 1, (1-w)*u+w*v = 0 := by
    rcases h with ⟨x,y⟩|⟨x,y⟩
    · have pos : 0 < u-v := by linarith
      exact ⟨u/(u-v),⟨div_nonneg x.le pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩,
        by field_simp;ring⟩
    have pos : 0 < v-u := by linarith
    exact ⟨-u/(v-u),⟨div_nonneg (neg_nonneg.mpr x) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩,
      by field_simp;ring⟩
  obtain ⟨w,mem,eq⟩ := aux _ _ sign
  refine ⟨w,mem,?_⟩
  simp only [orientReal,segmentAt] at *
  linear_combination eq

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
