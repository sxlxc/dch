module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Reading
import Mathlib.Tactic

/-! Two certificates at the same inner vertex have the same ray.
If the old exit is lost, the new exit lies strictly inside the old
clipped region, hence on the raw hull of the replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}


def facing (c : PointCertificate S T H) (high : Bool) :=
  if high then c.left else c.right

theorem front (c : PointCertificate S T H) (high : Bool) :
    facing c high ∈ frontier (clippedRegion (upperClosure T) H) := by
  cases high
  · exact c.rightExit
  exact c.leftExit

theorem clipped (c : PointCertificate S T H) (high : Bool) :
    facing c high ∈ clippedRegion (upperClosure T) H := by
  rw [← discretize_exact]
  have hf := (front c high).1
  rwa [← discretize_exact,(isClosed_upperClosure _).closure_eq] at hf

theorem raw (c : PointCertificate S T H) (high : Bool) :
    facing c high ∈ upperClosure T := (mem_clippedRegion.mp (clipped c high)).1

theorem unique (same : c.origin = q.origin)
    (now : facing c high ∈ frontier (clippedRegion (upperClosure T) H)) :
    facing c high = facing q high := by
  obtain ⟨sr,sl⟩ := c.rays.directions_congr q.rays same
  obtain ⟨_,_,_,_,_,lf,_,rf⟩ := q.rays.exits q.inside
  cases high
  · have eq (t : ℝ) : c.rays.rightPoint t = q.rays.rightPoint t := by
      simp [VertexRays.rightPoint,sl,same]
    change c.rays.rightPoint c.rightTime ∈ _ at now
    change c.rays.rightPoint c.rightTime = q.rays.rightPoint q.rightTime
    rw [eq] at now ⊢
    rw [((rf _ c.rightPos.le).mp now).trans ((rf _ q.rightPos.le).mp q.rightExit).symm]
  have eq (t : ℝ) : c.rays.leftPoint t = q.rays.leftPoint t := by
    simp [VertexRays.leftPoint,sr,same]
  change c.rays.leftPoint c.leftTime ∈ _ at now
  change c.rays.leftPoint c.leftTime = q.rays.leftPoint q.leftTime
  rw [eq] at now ⊢
  rw [((lf _ c.leftPos.le).mp now).trans ((lf _ q.leftPos.le).mp q.leftExit).symm]

theorem unchanged_iff (same : c.origin = q.origin) (shrink : upperClosure T ⊆ upperClosure V) :
    facing c high = facing q high ↔ facing c high ∈ upperClosure T := by
  refine ⟨fun eq => eq.symm ▸ raw q high,fun survive => unique same ⟨?_,?_⟩⟩
  · exact subset_closure (mem_clippedRegion.mpr ⟨survive,
      (mem_clippedRegion.mp (clipped c high)).2⟩)
  exact fun x => (front c high).2 (interior_mono (clippedRegion_mono shrink H) x)

theorem moving (same : c.origin = q.origin) (shrink : upperClosure T ⊆ upperClosure V)
    (changed : facing c high ≠ facing q high) :
    facing q high ∈ upperHull T ∧ facing q high ∈ interior (upperClosure V) := by
  have inside : facing q high ∈ interior (clippedRegion (upperClosure V) H) := by
    by_contra no
    exact changed (unique same.symm
      ⟨subset_closure (clippedRegion_mono shrink H (clipped q high)),no⟩).symm
  refine ⟨⟨subset_closure (raw q high),fun inner => (front q high).2 ?_⟩,
    interior_mono (fun _ m => (mem_clippedRegion.mp m).1) inside⟩
  apply interior_mono (s:=upperClosure T ∩ clippedRegion (upperClosure V) H)
  · exact fun _ m => mem_clippedRegion.mpr ⟨m.1,(mem_clippedRegion.mp m.2).2⟩
  rwa [interior_inter,Set.mem_inter_iff,and_iff_right inner]

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
