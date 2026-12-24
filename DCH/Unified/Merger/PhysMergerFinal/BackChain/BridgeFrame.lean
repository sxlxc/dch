module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Stages

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DisjointCore DisjointCoreBack
open GuardWindowBridge Schedule
open TieBookWrapper (Heap)
open scoped Classical

/-- The bridge queue preserves rows away from its ticket slots and dividers.
Installation preserves those live rows outside the owners and site table. -/
theorem bridged_agrees {p : DisjointCoreBack.Plan} {qs rs} {h : Heap} (out : Bridged p qs rs h)
    {xs : Finset ℕ} (live : xs ⊆ p.frame.keys)
    (queue : ∀ i ∈ xs, i ∉ p.events.map Event.slot ∧ i ∉ dividers p.events)
    (away : ∀ i ∈ xs, Away p.x i ∧ i ∉ sites p.jobs)
    (outside : ∀ g tab, JobTable p.x g tab p.jobs → ∀ i ∈ xs, OutsideTable p.x tab i) :
    Agrees p.frame h xs := by
  obtain ⟨g,_,drained,_,_,tab,table,ins⟩ := out.rows
  intro i m
  have q := queue i m
  have live' : i ∈ g := Finmap.mem_keys.mp (by
    rw [drained.domain, Finset.mem_sdiff]
    exact ⟨live m, fun hit => q.1 (List.mem_toFinset.mp hit)⟩)
  exact (ins.same i (away i m).1 live' (away i m).2 (outside g tab table i m)).trans
    (drained.keep i q.1 q.2)

#print axioms bridged_agrees

end DCH.Unified.Merger.PhysMergerFinal.BackChain
