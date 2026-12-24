module

public import DCH.Unified.Merger.MergerInit.Select
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Ray

/-- The line through the two source vertices is continued past the origin.
The exit test uses closed membership so it also handles vertical end walls. -/
structure Line (T : Finset Point) (d : Bool) (a b p z : Point) : Prop where
  increasing : a.1 < b.1
  origin : (if d then b else a) = p
  inside : p ∈ interior (upperClosure T)
  boundary : z ∈ upperHull T
  direction : if d then p.1 < z.1 else z.1 < p.1
  height : z.2 = edgeHeight a b z.1
  interval : ∀ x : ℝ, (if d then p.1 ≤ x else x ≤ p.1) →
    ((x,edgeHeight a b x) ∈ upperClosure T ↔ if d then x ≤ z.1 else z.1 ≤ x)

variable {S T : Finset Point} {a b p z : Point} {d : Bool}

theorem left_line (c : PointCertificate S T ∅)
    (lt : c.origin.1 < b.1) (slope : c.rays.toRight = some (edgeSlope c.origin b)) :
    Line T false c.origin b c.origin c.left := by
  obtain ⟨_,_,_,_,hl,eq,_⟩ := c.rays.exits c.inside
  obtain rfl := (eq _ c.leftPos.le).mp c.leftExit
  have same : clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]
  have inside := c.inside
  have hit := c.leftExit
  rw [same] at hl inside hit
  refine ⟨lt,rfl,inside,hit,?_,?_,?_⟩
  · simp [PointCertificate.left,VertexRays.leftPoint,slope,c.leftPos]
  · simp [PointCertificate.left,VertexRays.leftPoint,slope,edgeHeight];ring
  intro x hx
  change x ≤ c.origin.1 at hx
  have test := hl (c.origin.1-x) (sub_nonneg.mpr hx)
  have e : c.rays.leftPoint (c.origin.1-x) = (x,edgeHeight c.origin b x) := by
    simp [VertexRays.leftPoint,slope,edgeHeight];ring
  rw [e] at test
  rw [test]
  simp [PointCertificate.left,VertexRays.leftPoint,slope];constructor <;> intro <;> linarith

theorem right_line (c : PointCertificate S T ∅)
    (lt : a.1 < c.origin.1) (slope : c.rays.toLeft = some (edgeSlope a c.origin)) :
    Line T true a c.origin c.origin c.right := by
  obtain ⟨_,_,_,_,_,_,hr,eq⟩ := c.rays.exits c.inside
  obtain rfl := (eq _ c.rightPos.le).mp c.rightExit
  have same : clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]
  have inside := c.inside
  have hit := c.rightExit
  rw [same] at hr inside hit
  have height := (Edge.on_right (e:=⟨a,c.origin⟩) (.inl lt)).2
  change c.origin.2 = edgeHeight a c.origin c.origin.1 at height
  unfold edgeHeight at height
  refine ⟨lt,rfl,inside,hit,?_,?_,?_⟩
  · simp [PointCertificate.right,VertexRays.rightPoint,slope,c.rightPos]
  · simp [PointCertificate.right,VertexRays.rightPoint,slope,edgeHeight];linarith
  intro x hx
  change c.origin.1 ≤ x at hx
  have test := hr (x-c.origin.1) (sub_nonneg.mpr hx)
  have e : c.rays.rightPoint (x-c.origin.1) = (x,edgeHeight a c.origin x) := by
    simp [VertexRays.rightPoint,slope,edgeHeight];linarith
  rw [e] at test
  rw [test]
  simp [PointCertificate.right,VertexRays.rightPoint,slope];constructor <;> intro <;> linarith

def earlier (d : Bool) (x y : ℝ) : Prop := if d then x ≤ y else x < y

theorem Line.threshold (l : Line T d a b p z) {q : Point} (mem : q ∈ UpperChain T) :
    (if d then q.1 ≤ p.1 ∨ ¬ orientReal a b q < 0 else
      q.1 < p.1 ∧ orientReal a b q < 0) ↔ earlier d q.1 z.1 := by
  have h := RoofSite.vertex_height (mem_upperChain.mp mem)
  have test : orientReal a b q < 0 ↔ (q.1,edgeHeight a b q.1) ∉ upperClosure T := by
    have s := (closure_iff_roof.mp (mem_upperChain.mp mem).1).1
    rw [oriented _ _ _ l.increasing,closure_iff_roof]
    have pos := sub_pos.mpr l.increasing
    have neg (u : ℝ) : u*(b.1-a.1) < 0 ↔ u < 0 := by
      simpa using (show u*(b.1-a.1) < 0*(b.1-a.1) ↔ u < 0 from mul_lt_mul_iff_left₀ pos)
    simp [neg,s,sub_neg,h]
  rw [test]
  have dir := l.direction
  have domain := l.interval q.1
  cases d <;> simp [earlier] at domain dir ⊢ <;> grind

end Ray
end DCH.Unified.Merger.MergerInit
