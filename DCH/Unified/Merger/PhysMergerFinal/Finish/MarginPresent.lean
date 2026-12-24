module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginResidual
public import DCH.Unified.Merger.PhysMergerFinal.Finish.AddressPorts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexOldBody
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

theorem exterior_list (job : Start.Work root I J K G u b flip p xs h f src out) :
    (job.l ++ job.right).Nodup ∧ job.l ++ job.right ⊆ both (ArchivePath.archives job.data) := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  rw [job.post.interval] at nd
  have inc : (job.l ++ job.right).Sublist
      (job.l ++ (Extract.ids job.rows ++ job.right)) :=
    (List.Sublist.refl _).append (List.sublist_append_right ..)
  refine ⟨nd.sublist inc,?_⟩
  intro i mem
  have old := inc.subset mem
  rw [←job.post.interval] at old
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
  rw [ArchivePath.both_eq]
  exact List.mem_map_of_mem (Boundary.on_side job mem mz)

theorem exterior_present {us vs : List SiteData}
    (left : job.l = pre ++ us.map SiteData.addr)
    (right : job.right = vs.map SiteData.addr ++ post) :
    Present job.data root job.ext pre ((us ++ vs).map SiteData.addr) post := by
  have spine := job.post.spine
  obtain ⟨nd,sub⟩ := exterior_list job
  have eq : job.l ++ job.right = pre ++ ((us ++ vs).map SiteData.addr ++ post) := by
    simp [left,right]
  rw [eq] at spine nd sub
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  refine ⟨job.post.chains,?_,spine,nd,sub⟩
  have no := ArchivePath.root_out live.graph
  rw [ArchivePath.both_eq] at no ⊢
  exact fun m => no (((Indexing.sites_sub job).map _).subset m)

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
