module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRebase
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResident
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
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

abbrev siteKeys (x : Data) := x.both.flatMap SiteData.ids

theorem Relabeled.siteKeys_eq (a : Relabeled x dst) : siteKeys dst = siteKeys x := by
  rw [siteKeys,siteKeys,a.both,List.flatMap_map]
  exact congrArg (fun f => x.both.flatMap f) (funext fun z => Incident.siteIds _ _)

theorem siteBody (m : i ∈ siteKeys x) : i ∈ x.bodyIds := List.mem_append_right _ m

theorem siteLoc (nd : (x.ids root).Nodup) (m : i ∈ siteKeys x) : i ∉ locKeys x :=
  fun n => (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _ (List.mem_append_left _ n) _ m rfl

theorem siteCuts (nd : (x.ids root).Nodup) (m : i ∈ siteKeys x) :
    i ∉ (x.cuts b).flatMap Cut.ids := by
  intro hit
  obtain ⟨c,n,k⟩ := List.mem_flatMap.mp hit
  exact (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,mem_pool n,k⟩)) _ m rfl

open SpineCore
theorem Relabeled.site_jobs (a : Relabeled x dst) (b) : SpineCore.jobs dst b .site = SpineCore.jobs x b .site := by
  simp [SpineCore.jobs,a.archive,List.map_map,Function.comp_def,siteEntry,Incident.site,Option.map_map,
    Incident.owner]

theorem Relabeled.lane_jobs (a : Relabeled x dst) (b) : SpineCore.jobs dst b .lane = SpineCore.jobs x b .lane := by
  rw [SpineCore.jobs,SpineCore.jobs,a.lane,List.map_map];rfl

theorem schedule_sites {p : SpineCore.Patch} (nd : (x.ids root).Nodup)
    (m : p.addr ∈ siteKeys x) :
    p ∈ schedule x ↔ p ∈ (SpineCore.jobs x false .site).map Phase.site.patch ∨
      p ∈ (SpineCore.jobs x true .site).map Phase.site.patch := by
  have lane (b) : p ∉ (SpineCore.jobs x b .lane).map Phase.lane.patch := by
    intro hit
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp hit
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
    exact siteLoc nd m (cacheLoc (mem_all mv))
  have cut (b) : p ∉ (SpineCore.jobs x b .cut).map Phase.cut.patch := by
    intro hit
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp hit
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp n
    exact siteCuts nd m (List.mem_flatMap.mpr ⟨_,mc,List.mem_cons_self⟩)
  simp [schedule,lane,cut]

theorem Relabeled.site_port (a : Relabeled x dst) (nd : (x.ids root).Nodup)
    (nd' : (dst.ids root).Nodup) (m : i ∈ siteKeys x) :
    GraphRows.port dst i j ↔ GraphRows.port x i j := by
  have both (p : SpineCore.Patch) (e : p.addr = i) : p ∈ schedule dst ↔ p ∈ schedule x := by
    subst i
    rw [schedule_sites nd' (a.siteKeys_eq.symm ▸ m),a.site_jobs,a.site_jobs,schedule_sites nd m]
  constructor <;> rintro ⟨p,n,e,r⟩
  · exact ⟨_,(both _ e).mp n,e,r⟩
  exact ⟨_,(both _ e).mpr n,e,r⟩

theorem AdjacentRun.Processed.siteSame
    (p : Processed x (rinse h us) root d us dst g t gone)
    (nd : (x.ids root).Nodup) (sub : us ⊆ x.lane d) (m : i ∈ siteKeys x)
    (rd : h.lookup i = some row) : (repinned job us g).lookup i = some row := by
  have nr : i ≠ root := fun e => (List.nodup_cons.mp nd).1 (e ▸ siteBody m)
  apply column_eq rd
  intro j
  apply p.column
  · exact ⟨siteCuts nd m,fun e => (nr e).elim,fun n => (siteLoc nd m
      (List.mem_append_left _ (List.mem_append_left _ (List.map_subset _ (subAll sub) n)))).elim⟩
  exact fun n => (siteLoc nd m
      (List.mem_append_left _ (List.mem_append_right _ (List.map_subset _ (subAll sub) n)))).elim

theorem AdjacentRun.Processed.siteRows
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (m : i ∈ siteKeys x) :
    (body dst (repinned job us g)).lookup i = base.lookup i := by
  have nd := live.graph.unique
  have n : i ∈ base := by
    rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (siteBody m)
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp n
  have old := live.placed.keep _ n (by
    intro v mv
    have z := List.mem_toFinset.mp mv
    exact ⟨fun e => siteLoc nd m (e.symm ▸ addrLoc z),
      fun e => siteLoc nd m (e.symm ▸ cacheLoc z)⟩)
  obtain ⟨q,lk,eq⟩ := Codec.prior_read live ov (old.trans rd)
  have m' : i ∈ siteKeys dst := a.siteKeys_eq.symm ▸ m
  have off : i ∉ dst.all.map Loc.addr := fun n => siteLoc p.state.unique m'
    (List.mem_append_left _ (List.mem_append_left _ n))
  rw [GraphRows.body,mapped_read _ (siteBody m') (p.siteSame (job:=job) nd sub m lk),
    GraphRows.stripped,ite_eq_right off,rd,←eq]
  congr 1
  funext j
  simp only [GraphRows.rewind,a.site_port nd p.state.unique m]

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
