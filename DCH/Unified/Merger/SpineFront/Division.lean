module
public import DCH.Unified.Merger.SpineFront.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath Extract CutList RetireQueue
variable {x : Data} {base g h out k owned ext f : Heap} {root : ℕ} {tab : IncidentTable}
  {zs : List SiteData} {l r : List ℕ} {t : State}

structure Division (x : Data) (zs : List SiteData) (out owned ext : Heap) : Prop where
  keys : owned.keys = (zs.flatMap SiteData.ids).toFinset
  footprint : (zs.flatMap SiteData.ids).Nodup
  queue : WindowQueue.Rows owned zs
  closed : ∀ z ∈ zs, ClosedSite x owned z
  rest : ∀ z ∈ remainder x zs, ClosedSite x ext z
  away : ∀ i ∉ zs.flatMap SiteData.ids, ext.lookup i = out.lookup i
  reserve : archiveReserve (remainder x zs) + archiveReserve zs = x.reserve

theorem divide (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (log : Unlinked x root h out l (zs.map SiteData.addr) r)
    (perm : x.both.Perm (remainder x zs ++ zs))
    (sp : Split t.heap k f) (dom : k.keys = out.keys) (queue : WindowQueue.Rows k zs)
    (same : ∀ i ∉ zs.map SiteData.addr, k.lookup i = out.lookup i) :
    ∃ owned ext, Split t.heap owned (ext ∪ f) ∧ ext.Disjoint f ∧
      Split k owned ext ∧ Division x zs out owned ext := by
  have sub : zs ⊆ x.both := fun _ m => perm.symm.subset (List.mem_append_right _ m)
  have nd := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.1
  rw [(perm.flatMap_right _).nodup_iff,List.flatMap_append] at nd
  obtain ⟨_,uniq,sep⟩ := List.nodup_append.mp nd
  have content : Contents x base k := by
    intro i m
    refine (same i ?_).trans (payload live ov log i m)
    intro hit
    apply (content_off live.graph m).2.2
    rw [both_eq];exact List.map_subset _ sub hit
  have mem : ∀ i ∈ zs.flatMap SiteData.ids, i ∈ k := by
    intro i m
    rw [←Finmap.mem_keys,dom,log.keys,ov.keys,live.placed.keys,Finset.mem_union,
      live.graph.cover,List.mem_toFinset]
    exact .inl (.tail _ (List.mem_append_right _
      ((perm.flatMap_right _).mem_iff.mpr (by rw [List.flatMap_append];exact List.mem_append_right _ m))))
  obtain ⟨a,frag⟩ := fragments mem
  obtain ⟨e,part,keep⟩ := DisjointCoreFront.separate frag.read
  have inside (i) (m : i ∈ zs.flatMap SiteData.ids) : a.lookup i = k.lookup i := by
    rw [part.eq,Finmap.lookup_union_left ((frag.mem i).mpr m)]
  have outside (i) (m : i ∉ zs.flatMap SiteData.ids) : e.lookup i = k.lookup i :=
    keep _ (by rw [Finmap.mem_keys,frag.mem];exact m)
  have dis := sp.sep
  rw [part.eq] at dis
  obtain ⟨af,ef⟩ := rows_disjoint_union_left.mp dis
  refine ⟨a,e,⟨by rw [sp.eq,part.eq,Finmap.union_assoc],
    rows_disjoint_union_right.mpr ⟨part.sep,af⟩⟩,ef,part,?_,uniq,?_,?_,?_,?_,account perm⟩
  · ext i;rw [Finmap.mem_keys,frag.mem,List.mem_toFinset]
  · exact Cursor.moveRows queue fun i m => inside i ((Cursor.subkeys _).subset m)
  · exact fun z m => move_closed (content.closed live.graph (sub m))
      fun i n => inside i (List.mem_flatMap.mpr ⟨z,m,n⟩)
  · exact fun z m => move_closed (content.closed live.graph (List.mem_filter.mp m).1)
      fun i n => outside i (fun hit => sep i (List.mem_flatMap.mpr ⟨z,m,n⟩) i hit rfl)
  intro i m
  refine (outside _ m).trans (same _ ?_)
  intro hit
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
  exact m (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩)

end DCH.Unified.Merger.SpineFront
