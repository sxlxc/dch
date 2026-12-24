module
public import DCH.Unified.Merger.DisjointCore.SeedTiling
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp Filter
variable {I J : Inputs} {x : Data} {t : Params}

/-- The equality named by an owner has no source locator at its column.
The stored vertices are the two bypass sources on the incident edges. -/
theorem owner_column (ok : J.Legal) {b : Bool} {s : SiteData} {o : OwnerRec}
    (cross : atCrossing t J b s o) :
    ∃ p : Point, (o.left.eval t).1 < p.1 ∧ p.1 < (o.right.eval t).1 ∧
      s.lo.vertex.eval t = o.leftSrc.eval t ∧ s.hi.vertex.eval t = o.rightSrc.eval t ∧
      ∀ q ∈ J.points, q.1 ≠ p.1 := by
  obtain ⟨_,_,l,r,e,f,same,_,_,lo,hi⟩ := cross
  refine ⟨e.point,lo,hi,congrArg (Loc.eval t) l,congrArg (Loc.eval t) r,?_⟩
  intro q m
  have either : q ∈ J.side b ∨ q ∈ J.side (!b) := by
    cases b <;> simp [Inputs.points,Inputs.side] at m ⊢ <;> tauto
  rcases either with u|u
  · exact e.no_vertex (mem_upperChain.mp ((ok.side_canonical b) ▸ u))
  rw [same]
  exact f.no_vertex (mem_upperChain.mp ((ok.side_canonical (!b)) ▸ u))

theorem Certificate.first_owner (c : Certificate t J x)
    (nonempty : (initialBridges J.left J.right).1 ≠ []) :
    ∃ b s o, s ∈ x.archive b ∧ o ∈ s.owner ∧ atCrossing t J b s o := by
  obtain ⟨edge,m⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨o,mo,_⟩ := List.mem_map.mp (c.bridges.mem_iff.mpr m)
  obtain ⟨s,ms,os⟩ := List.mem_filterMap.mp mo
  rcases List.mem_append.mp ms with h|h
  · exact ⟨false,s,o,h,os,(c.directions false).crossings s h o os⟩
  exact ⟨true,s,o,h,os,(c.directions true).crossings s h o os⟩

theorem Logical.initial_crossing {u : Point → ℕ} (l : Logical x I ∅ u) :
    ∀ᶠ t in levels, let J := painted t I ∅
      ∃ b s o, ∃ p : Point, s ∈ x.archive b ∧ o ∈ s.owner ∧ atCrossing t J b s o ∧
        (o.left.eval t).1 < p.1 ∧ p.1 < (o.right.eval t).1 ∧ ∀ q ∈ J.points, q.1 ≠ p.1 := by
  filter_upwards [seed_geometry I l.legal,l.cert] with t g c
  obtain ⟨pad,_,_,_,ne⟩ := g
  obtain ⟨b,s,o,ms,mo,cross⟩ := c.first_owner ne
  obtain ⟨p,lo,hi,_,_,absent⟩ := owner_column pad.legal cross
  exact ⟨b,s,o,p,ms,mo,cross,lo,hi,absent⟩

end DCH.Unified.Merger.DisjointCore
