module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PrepFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCoreBack BackChain
open TieBookWrapper (Heap Mem)
open scoped Classical

namespace BackPrep

/-- Archive linking touches the two rows where one chain meets the other. -/
def FreshSites.writeRows {z : Segment} (f : FreshSites z) : Finset ℕ :=
  if f.plain.isEmpty || f.crossing.isEmpty then ∅ else
    (f.plain.getLast?.toList ++ f.crossing.head?.toList).toFinset

theorem FreshSites.link_agrees {z : Segment} (f : FreshSites z) (h : Heap)
    {xs : Finset ℕ} (apart : Disjoint xs f.writeRows) : Agrees h (f.link h) xs := by
  intro i m
  unfold FreshSites.link linkHeap
  by_cases empty : (f.plain.isEmpty || f.crossing.isEmpty) = true
  · rw [ite_eq_left empty]
  rw [ite_eq_right empty]
  have off : i ∉ f.writeRows := fun hit => Finset.disjoint_left.mp apart m hit
  have tail : f.plain.getLast? ≠ some i := by
    intro e
    exact off (by simp [FreshSites.writeRows,empty,e])
  have head : f.crossing.head? ≠ some i := by
    intro e
    exact off (by simp [FreshSites.writeRows,empty,e])
  rw [updField_lookup_ne _ _ head,updField_lookup_ne _ _ tail]

theorem siteLinkHeap_agrees {l r : Segment} (west : FreshSites l) (east : FreshSites r) (h : Heap)
    {xs : Finset ℕ} (apart : Disjoint xs (west.writeRows ∪ east.writeRows)) :
    Agrees h (siteLinkHeap west east h) xs := by
  have off := Finset.disjoint_union_right.mp apart
  intro i m
  exact (east.link_agrees (west.link h) off.2 i m).trans (west.link_agrees h off.1 i m)

end BackPrep

namespace BackChain

/-- Carry a slab's readiness from before a preparation through
both preparation and archive linking in one framing step. -/
theorem preparedSlab_after_link {s : Mem} {j : Fin 10} {high : Bool}
    (prep : Preparation j high s) {p : Slab.Plan} {b a f : Heap} (ready : Slab.Footprint p s.heap b a f)
    {westPlan eastPlan : Segment} (west : BackPrep.FreshSites westPlan) (east : BackPrep.FreshSites eastPlan)
    (prepApart : Disjoint (Slab.readRows p b a f) prep.writeRows)
    (linkApart : Disjoint (Slab.readRows p b a f) (west.writeRows ∪ east.writeRows)) :
    ∃ f', Slab.Ready p (BackPrep.siteLinkHeap west east prep.output.heap) f' := by
  exact Slab.Ready.frame_preserve ready fun i m =>
    (BackPrep.siteLinkHeap_agrees west east prep.output.heap linkApart i m).trans
      (prep.agrees ready.live prepApart i m)

#print axioms preparedSlab_after_link

end BackChain
end DCH.Unified.Merger.PhysMergerFinal
