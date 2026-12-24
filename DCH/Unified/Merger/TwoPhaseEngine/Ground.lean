module
public import DCH.Unified.Merger.TwoPhaseEngine.Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open CutList SideQueue RetireQueue ArchivePath

def Slab.ids (a : Slab τ scan) := a.sites.map SiteData.addr
def Slab.footprint (a : Slab τ scan) := a.sites.flatMap SiteData.ids
def Slab.ext (a : Slab τ scan) (d : Bool) :=
  (scan.data.archive d).filter fun z => decide (z.addr ∉ a.ids)

theorem Slab.original (a : Slab τ scan) {z : SiteData} (m : z ∈ a.sites) :
    z ∈ scan.x.both ∧ z.owner = none := by
  rcases List.mem_append.mp ((collect a.rows).subset m) with h|h <;>
    exact ⟨both_mem (a.archive h).1,(a.archive h).2.1⟩

theorem Slab.subRows (a : Slab τ scan) : a.footprint ⊆ siteRows scan.x := by
  intro i m
  obtain ⟨z,mz,h⟩ := List.mem_flatMap.mp m
  obtain ⟨n,plain⟩ := a.original mz
  exact List.mem_flatMap.mpr ⟨z,n,by simpa [SiteData.ids,plain,unowned] using h⟩

theorem Slab.subIds (a : Slab τ scan) : a.ids ⊆ a.footprint := by
  intro i m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩

theorem Slab.distinct (a : Slab τ scan) : a.ids.Nodup := by
  have nd := a.unique
  have sub : ∀ zs : List SiteData, (zs.map SiteData.addr).Sublist (zs.flatMap SiteData.ids) := by
    intro zs
    induction zs with
    | nil => exact .slnil
    | cons z zs ih =>
      change (z.addr :: _).Sublist (z.ids ++ _)
      rw [show z.ids = z.addr :: z.ids.tail by simp [SiteData.ids]]
      exact .cons_cons _ (ih.trans (List.sublist_append_right _ _))
  exact (sub _).nodup nd

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

/-- All historical payloads are present together before the opening loop.
A stationary header may already have been routed by the incidence scan.
The reverse headers still belong to the exterior at this point. -/
theorem Slab.resident (a : Slab τ (ofScan scan)) {k : Heap}
    (paths : Chains k (archives scan.data))
    (queue : WindowQueue.Rows k (side scan.zs (!b)))
    (sta : ∀ z ∈ side scan.zs (!b), ClosedSite scan.x k z)
    (ext : ∀ d, ∀ z ∈ scan.data.archive d, ClosedSite scan.x k z) :
    ∀ z ∈ a.sites, z.addr ∈ k ∧ ClosedSite scan.x k z := by
  intro z m
  have outside (d) (hit : z ∈ scan.data.archive d) : z.addr ∈ k ∧ ClosedSite scan.x k z :=
    ⟨(paths.path d).1.member (List.mem_map_of_mem hit),ext _ _ hit⟩
  rcases List.mem_append.mp ((collect a.rows).subset m) with west|east
  · obtain ⟨mem,_,pol⟩ := a.archive west
    by_cases sel : selected scan.v z.addr
    · obtain ⟨_,_,_,_,_,_,_,route,_⟩ := scan.scan.edit.edit.routed.result
      have n : unowned z ∈ scan.zs := route.order.symm.subset (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨(a.original m).1,decide_eq_true sel⟩))
      have hit : reset (unowned z) ∈ side scan.zs (!b) := mem_side.mpr ⟨_,n,pol,rfl⟩
      obtain ⟨_,_,_,_,lk⟩ := queue.read (List.mem_map_of_mem hit)
      have old := sta _ hit
      exact ⟨Finmap.mem_of_lookup_eq_some lk,old.closed,old.length,old.tree,old.stored,old.lo,old.hi⟩
    apply outside (!b)
    rw [scan.scan.edit.edit.routed.archives]
    exact List.mem_filter.mpr ⟨mem,decide_eq_true sel⟩
  exact outside b (a.exterior z east)

theorem spliced_lanes (scan : ReachableScan D r I J K G u b flip p xs f s) {frame : Heap}
    (same : ∀ i ∉ siteRows scan.x, frame.lookup i = scan.s.heap.lookup i) (d : Bool) :
    (scan.data.lane d).map Loc.point = source J G d ∧
      (∃ j, TaggedLane.Tagged frame (scan.data.lane d) j) ∧
      ∀ q ∈ scan.data.lane d, TaggedLane.Live frame q := by
  have edit := scan.scan.edit.edit
  have keep (i) (off : i ∉ siteRows scan.x) : frame.lookup i = scan.q.heap.lookup i :=
    (same i off).trans (scan.scan.edit.station.released.2.2 i (fun hit => off (site_subset edit hit)))
  obtain ⟨pts,⟨j,path⟩,rows⟩ := edit.routed.paths d
  refine ⟨pts,⟨j,path.move fun q m => keep _ fun hit => (lane_safe edit d q m _ hit).1 rfl⟩,?_⟩
  intro q m
  have off := lane_safe edit d q m
  obtain ⟨⟨c,rc,six⟩,rec_,⟨w,rd,inc,cut⟩,lk⟩ := rows q m
  exact ⟨⟨c,(keep _ fun hit => (off _ hit).2.1 rfl).trans rc,six⟩,
    rec_,⟨w,(keep _ fun hit => (off _ hit).2.2.1 rfl).trans rd,inc,cut⟩,
    (keep _ fun hit => (off _ hit).2.2.2 w rd inc).trans lk⟩

end DCH.Unified.Merger.TwoPhaseEngine
