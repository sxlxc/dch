module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CanonicalRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPortFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBridge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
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
open GraphRows SpineCore.Init
variable {x : Data} {h g placed : Heap} {w : SpineBack.Window} {i : ℕ} {ns : List ℕ}
  {r : ℕ} {tab : IncidentTable}

theorem Restored.pack (a : Restored x placed (canonical x h)) : Restored x placed h := by
  obtain ⟨t,m,rd,off⟩ := a
  refine ⟨_,m,?_,fun i a b => (off i a b).trans (canonical_off b)⟩
  intro i j v lk test skip
  obtain ⟨q,k,e⟩ := rd lk test skip
  refine ⟨_,(packed x h).read k,?_⟩
  by_cases p : j = 7
  · rw [compress_keep (fun hit : masked x h i => skip p hit.1),e]
  rw [compress_other p,e]

namespace PinCourse

theorem cache_canonical (nd : x.bodyIds.Nodup) (m : i ∈ x.all.map Loc.cache) :
    (canonical x h).lookup i = h.lookup i := by
  apply canonical_off
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact fun e => nd.1.1.1.2.2 _ e _ m rfl

theorem site_canonical (nd : x.bodyIds.Nodup) (m : i ∈ x.both.flatMap SiteData.ids) :
    (canonical x h).lookup i = h.lookup i := by
  apply canonical_off
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact fun e => nd.2.2 _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ e))) _ m rfl

theorem owner_canonical (nd : x.bodyIds.Nodup)
    {o : OwnerRec} (m : o ∈ DisjointCoreFront.owners x) :
    (canonical x h).lookup o.addr = h.lookup o.addr := by
  obtain ⟨z,mz,eq⟩ := List.mem_filterMap.mp m
  exact site_canonical nd (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids,eq]⟩)

theorem line_canonical (nd : x.bodyIds.Nodup)
    (sub : ns ⊆ x.both.map SiteData.addr) (line : Extract.line h ns) :
    Extract.line (canonical x h) ns := by
  have eq : ∀ i ∈ ns, (canonical x h).lookup i = h.lookup i := by
    intro i mi
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp (sub mi)
    exact site_canonical nd (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩)
  exact ⟨line.1.move fun i mi q lk => ⟨_,(eq _ mi).trans lk,rfl⟩,
    line.2.move fun i mi q lk => ⟨_,(eq _ (List.mem_reverse.mp mi)).trans lk,rfl⟩⟩

theorem Circuit.restore (c : Circuit x h w) (sub : w.sites.full ⊆ x.both)
    (nd : x.bodyIds.Nodup) : Circuit x (canonical x h) w := by
  refine ⟨c.plain,line_canonical nd ?_ c.west,line_canonical nd ?_ c.fresh,?_,?_⟩
  · apply List.Subset.trans _ (List.map_subset SiteData.addr sub)
    intro i hi
    simp only [Window.left,Window.right,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · apply List.Subset.trans _ (List.map_subset SiteData.addr sub)
    intro i hi
    simp only [Window.fresh,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · intro o mo q lk
    exact c.owner o mo q ((owner_canonical nd mo).symm.trans lk)
  intro d z mz
  obtain ⟨_,_,br,_,lk,ptr⟩ := c.cut d z mz
  refine ⟨_,_,br,_,(canonical_off ?_).trans lk,ptr⟩
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have m : z.addr ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨z,Cut.both mz,List.mem_cons_self⟩
  exact fun e => nd.1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ e)) _ m rfl

end PinCourse

end DCH.Unified.Merger.PhysMergerFinal.Finish
