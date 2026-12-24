module
public import DCH.Unified.Merger.DisjointCoreWindow.SiteContents
public import DCH.Unified.Merger.DisjointCoreWindow.SideExterior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SideQueue SplitterFast Scrubbing

variable {x : Data} {r : ℕ} {h g old : Heap} {s : Store R_win 10}
  {zs : List SiteData} {d : SiteData} {b : Bool}

structure ClosedSite (x : Data) (g : Heap) (z : SiteData) : Prop where
  closed : z.closed = true
  length : z.keys.length = z.inner.length
  tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
  stored : ∀ i row, z.storage.lookup i = some row → g.lookup i = some row
  lo : z.lo.stored x g
  hi : z.hi.stored x g

theorem Contents.rewire (contents : Contents x old h) (graph : Graph x r old)
    (log : Rewired h g zs) (perm : zs.Perm (queueSites x s)) : Contents x old g := by
  intro i m
  refine (log.away _ ?_).trans (contents _ m)
  intro hit
  apply (content_off graph m).2.2
  rw [both_eq];exact ((headers perm _).mp hit).1

theorem Contents.closed (contents : Contents x old g) (graph : Graph x r old)
    (m : d ∈ x.both) : ClosedSite x g d := by
  obtain ⟨b,mb⟩ : ∃ b, d ∈ x.archive b :=
    (List.mem_append.mp m).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  obtain ⟨_,len,tree,store,_⟩ := (graph.resident b).trees d mb
  have same {i} (pos : i ∈ contentKeys d) := contents i (List.mem_flatMap.mpr ⟨d,m,pos⟩)
  have move (a : BoundRec) (ma : a ∈ [d.lo,d.hi]) (st : a.stored x old) : a.stored x g := by
    have pos : a.addr ∈ contentKeys d := by
      simp at ma;rcases ma with rfl|rfl <;> simp [contentKeys]
    refine ⟨st.1,(same pos).trans st.2.1,?_⟩
    intro l ml
    obtain ⟨u,v,lk,more⟩ := st.2.2 l ml
    have hit : l.addr ∈ contentKeys d := by
      change a.line = some l at ml
      simp at ma;rcases ma with rfl|rfl <;> simp [contentKeys,ml]
    exact ⟨u,v,(same hit).trans lk,more⟩
  obtain ⟨_,lo,hi⟩ := site_old graph m
  refine ⟨?_,len,tree,?_,move _ (by simp) lo,move _ (by simp) hi⟩
  · obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mb
    exact ((graph.resident b).rows i lt).2.2.2.1
  intro i row rd
  exact (same (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))))).trans (store i row rd)

theorem Contents.queued (contents : Contents x old g) (graph : Graph x r old)
    (perm : zs.Perm (queueSites x s)) (m : d ∈ side zs b) : ClosedSite x g d := by
  obtain ⟨y,my,_,rfl⟩ := mem_side.mp m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (perm.subset my)
  have site := contents.closed graph (List.mem_filter.mp mz).1
  exact ⟨site.closed,site.length,site.tree,site.stored,site.lo,site.hi⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
