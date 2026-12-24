module
public import DCH.Unified.Merger.TwoPhaseEngine.RetainedRegion
public import DCH.Unified.Merger.TwoPhaseEngine.VacantJobs
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseReady
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine
open scoped Classical

variable {S T : Finset Point} {L : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin R_win → Word} {limit : ℕ}

/-- The retained header rows are determined by the packer. The input owns
their payloads and the descriptors borrowed by the reverse worklist. -/
theorem Constructed.layout (built : Constructed x b τ base zs blocks start regs v ys)
    (region : Region base f (zs.reverse.flatMap payloadRows ++ ys.reverse.flatMap descriptors)) :
    ∃ rest, Region rest f (zs.reverse.flatMap SiteData.ids) ∧ Refine.Layout rest v (jobs blocks ys) [] := by
  obtain ⟨info,⟨g,kept,push,_⟩,_⟩ := built
  obtain ⟨rest,bounds,retained⟩ := (Region.retain kept region).move.partition
  have live : Region v.heap rest (ys.reverse.flatMap SiteData.ids) := by
    simpa using Region.build (xs:=[]) push (by simpa using bounds)
  refine ⟨rest,retained,?_⟩
  simp only [Refine.Layout,footprint,(jobs_sites info.models).1,List.append_nil]
  exact ⟨live.split,live.unique,by simp,info.worklist,info.head,info.zero,info.clear,by
    simp [StackRows]⟩

theorem Constructed.vacant (built : Constructed x b τ base zs blocks start regs v ys)
    (widths : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1)
    (layout : Refine.Layout f v (jobs blocks ys) []) (size : v.size ≤ limit)
    (empty : ∀ z ∈ ys, z.inner = []) (fuel : ℕ) :
    ∃ P, Maintains x b τ f limit P ∧ P v (jobs blocks ys) [] fuel := by
  obtain ⟨info,⟨g,_,stack,found⟩,_⟩ := built
  refine ⟨Vacant tab b τ f limit,Vacant.maintains ..,layout,size,g,?_,?_⟩
  · rw [(jobs_sites info.models).1,List.reverse_reverse];exact stack
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites info.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs info.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  exact ⟨block,z,rfl,model,widths _ mb,empty _ mz,(info.flags _ mem).2.1,
    (info.flags _ mem).2.2,(found _ mz).2.2⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
