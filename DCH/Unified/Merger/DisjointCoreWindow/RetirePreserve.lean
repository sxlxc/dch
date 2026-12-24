module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue ArchivePath

variable {x : Data} {s t v : Store R_win 10} {g h k old : Heap} {zs : List SiteData}
  {r : ℕ} {b : Bool} {z : SiteData}

theorem queue_sub (route : Routed x v s h g zs) :
    (side zs b).flatMap SiteData.ids ⊆ (extracted v x.both).flatMap SiteData.ids := by
  rw [side,List.flatMap_map]
  change (List.filter _ zs).flatMap SiteData.ids ⊆ _
  exact List.Subset.trans (List.filter_sublist.flatMap SiteData.ids).subset
    (List.Subset.trans (route.order.flatMap_right _).subset (unowned_sublist _).subset)

theorem outside (graph : Graph x r old) (route : Routed x v s h g zs)
    (m : z ∈ exterior v (x.archive b)) (d : Bool) :
    ∀ i ∈ z.ids, i ∉ (side zs d).flatMap SiteData.ids := by
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  have perm := (archive_split v x.both).flatMap_right SiteData.ids
  rw [perm.nodup_iff,List.flatMap_append] at nd
  obtain ⟨mem,off⟩ := List.mem_filter.mp m
  have ext : z ∈ exterior v x.both := List.mem_filter.mpr ⟨both_mem mem,off⟩
  exact fun i hi hit => (List.nodup_append.mp nd).2.2 _ (List.mem_flatMap.mpr ⟨z,ext,hi⟩)
    _ (queue_sub route hit) rfl

theorem other (graph : Graph x r old) (route : Routed x v s h g zs) :
    ∀ i ∈ (side zs (!b)).flatMap SiteData.ids, i ∉ (side zs b).flatMap SiteData.ids := by
  have nd := routed_unique graph route
  rw [List.flatMap_append] at nd
  have dis := (List.nodup_append.mp nd).2.2
  cases b
  · exact fun i m n => dis i n i m rfl
  exact fun i m n => dis i m i n rfl

theorem move_closed (cl : ClosedSite x g z) (fixed : ∀ i ∈ z.ids, k.lookup i = g.lookup i) :
    ClosedSite x k z := by
  have bound (a : BoundRec) (m : a ∈ [z.lo,z.hi]) (rd : a.stored x g) : a.stored x k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    refine ⟨rd.1,(fixed _ ?_).trans rd.2.1,?_⟩
    · rcases m with rfl|rfl <;> simp [SiteData.ids]
    intro l hit
    obtain ⟨u,w,lk,rest⟩ := rd.2.2 l hit
    refine ⟨u,w,(fixed _ ?_).trans lk,rest⟩
    change a.line = some l at hit
    rcases m with rfl|rfl <;> simp [SiteData.ids,hit]
  refine ⟨cl.closed,cl.length,cl.tree,?_,bound _ (by simp) cl.lo,bound _ (by simp) cl.hi⟩
  intro i row lk
  exact (fixed i (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))))).trans (cl.stored i row lk)

theorem Reclaimed.stationary (log : Reclaimed s t g k (side zs b) b)
    (graph : Graph x r old) (route : Routed x v s h g zs)
    (cl : ∀ z ∈ side zs (!b), ClosedSite x g z) :
    WindowQueue.Rows k (side zs (!b)) ∧ ∀ z ∈ side zs (!b), ClosedSite x k z := by
  have same := fun i m => log.localKeep i (other (b:=b) graph route i m)
  exact ⟨Cursor.moveRows (route.log.newRows _) (fun i m => same i ((Cursor.subkeys _).subset m)),
    fun z m => move_closed (cl z m) fun i n => same i (List.mem_flatMap.mpr ⟨z,m,n⟩)⟩

theorem Reclaimed.exterior (log : Reclaimed s t g k (side zs b) b)
    (graph : Graph x r old) (route : Routed x v s h g zs)
    (chains : Chains g (exteriorIds v x)) : Chains k (exteriorIds v x) := by
  have keep (d i) (m : i ∈ exteriorIds v x d) : k.lookup i = g.lookup i := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact log.localKeep _ (outside graph route mz b _ (by simp [SiteData.ids]))
  exact ⟨fun d => ⟨(chains.path d).1.move (fun _ m _ lk => ⟨_,(keep d _ m).trans lk,rfl⟩),
    (chains.path d).2.move (fun _ m _ lk =>
      ⟨_,(keep d _ (List.mem_reverse.mp m)).trans lk,rfl⟩)⟩,chains.unique⟩

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
