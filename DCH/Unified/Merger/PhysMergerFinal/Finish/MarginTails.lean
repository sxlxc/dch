module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginMove
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPresent
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPlain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}


namespace Margin
open TwoPhaseEngine
open ArchivePath (both)
variable {pre post : List ℕ} {base : Heap}
  {job : Start.Work root I J K G u b flip p xs h f src out}

def tails (zs : List SiteData) := zs.flatMap fun z => z.ids.tail

theorem disjoint_tails {all : List SiteData} {z : SiteData} {i : ℕ}
    (nd : (all.flatMap SiteData.ids).Nodup)
    (m : z ∈ all) (n : i ∈ z.ids.tail) : i ∉ all.map SiteData.addr := by
  induction all with
  | nil => contradiction
  | cons u rest ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨head,tail,apart⟩ := List.nodup_append.mp nd
    have uq : u.ids = u.addr :: u.ids.tail := by simp [SiteData.ids]
    intro hit
    rcases List.mem_cons.mp m with rfl|m <;> rcases List.mem_cons.mp hit with eq|hit
    · rw [uq] at head
      exact (List.nodup_cons.mp head).1 (eq ▸ n)
    · exact apart _ (List.mem_of_mem_tail n) _ ((address_list _).subset hit) rfl
    · exact apart _ (by rw [uq];exact List.mem_cons_self) _
        (List.mem_flatMap.mpr ⟨_,m,List.mem_of_mem_tail n⟩) eq.symm
    exact ih tail m hit

variable {zs us vs : List SiteData}

theorem tails_sub (sub : zs ⊆ job.data.both) {i : ℕ} (m : i ∈ tails zs) :
    i ∈ job.data.both.flatMap SiteData.ids := by
  obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨z,sub mz,List.mem_of_mem_tail n⟩

theorem untouched (sub : zs ⊆ job.data.both) (free : Region job.ext base (tails zs))
    (i : ℕ) (m : i = root ∨ i ∈ both (ArchivePath.archives job.data)) :
    base.lookup i = job.ext.lookup i := by
  apply off_read free
  intro n
  rcases m with rfl|m
  · obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
    have inc := ((Indexing.sites_sub job).flatMap SiteData.ids).subset (tails_sub sub n)
    exact (List.nodup_cons.mp live.graph.unique).1
      (List.mem_append_right _ inc)
  rw [ArchivePath.both_eq] at m
  obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp n
  exact disjoint_tails (List.nodup_append.mp (Indexing.old_unique job)).2.1 (sub mz) n m

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
