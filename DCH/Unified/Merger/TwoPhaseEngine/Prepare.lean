module
public import DCH.Unified.Merger.TwoPhaseEngine.History
public import DCH.Unified.Merger.TwoPhaseEngine.Retirement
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
open SideQueue Opening RetireQueue
def prepareRows (b : Bool) : Routine R_win 10 :=
  .seq (win 8) (openStationary b) retireReversed

theorem Slab.reverse_reserve (a : Slab τ scan) : archiveReserve (side a.sites b) = 0 := by
  have eq := a.route_order true
  change side a.sites b = _ at eq
  rw [eq,archiveReserve,List.map_map]
  apply List.sum_eq_zero
  intro x m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  have nil := (reverse_descriptor a.aligned z mz).2.2.1
  obtain ⟨_,_,live⟩ := a.closed
  obtain ⟨_,tree⟩ := (live z ((collect a.rows).symm.subset (List.mem_append_right _ mz))).2.tree
  have empty : z.entries = [] := by simp [SiteData.entries,nil]
  obtain ⟨_,_,phi,_⟩ := (show SplitterFast.closed _ _ _ _ _ from tree).resolve_right
    (fun h => h.1 empty)
  change siteReserve z = 0
  simp [siteReserve,nil,phi]

theorem Slab.side_unique (a : Slab τ scan) (d : Bool) :
    ((side a.sites d).flatMap SiteData.ids).Nodup := by
  rw [side,List.flatMap_map]
  exact a.unique.sublist (List.filter_sublist.flatMap SiteData.ids)

/-- Consume the old reversed queue and open the forward payloads.
The reverse tags below describe the history, not live output headers. -/
theorem EngineInput.prepareRows_runs (e : EngineInput τ scan) :
    let a := e.toSlab
    let start := routeStart e
    let dead := ((stream true a.rows).flatMap SiteData.ids).toFinset
    ∃ t ys m gone table, (prepareRows b).Runs start t (fixedCost+4670) start.size ∧
      ReleasesAll (prepareRows b) start t (fixedCost+4670) start.size (gone ∪ dead) ∧
      t.heap.keys = e.state.heap.keys \ (gone ∪ dead) ∧ Disjoint gone dead ∧
      (∀ i ∉ a.sites.flatMap SiteData.ids, t.heap.lookup i = e.state.heap.lookup i) ∧
      Batch t.heap table 32 ((stream false a.rows).map reset) ys m gone ∧
      Worklist t.heap ys ∧ archiveReserve ys = archiveReserve (stream false a.rows) + surcharge m ∧
      ∃ hist, List.Forall₂ (HistoricalRow τ a.view (scan.x.family τ (!b)))
        a.w.faces.part.live.bands hist ∧ stream false hist = ys ∧
        stream true hist = (stream true a.rows).map reset ∧
        (JoinedColors a.w.faces.part.live (a.sites.map reset) →
          OpeningHistory τ a.w.faces.part.live (hist.map Prod.snd)) := by
  intro a start dead
  obtain ⟨v,ys,m,gone,table,go,aud,hp,away,batch,rows,_,ptr,live,bill,_⟩ := e.openStationary_runs
  have west : side a.sites (!b) = _ := a.route_order false
  have east : side a.sites b = _ := a.route_order true
  have de : ((side a.sites b).flatMap SiteData.ids).toFinset = dead := by
    rw [east,List.flatMap_map];rfl
  have small : (side a.sites b).length ≤ 32 := by
    rw [side,List.length_map]
    apply (List.length_filter_le _ _).trans
    simpa [Slab.sites] using a.small.trans (show 24 ≤ 32 by decide)
  change WindowQueue.Rows v.heap ((stream true a.rows).map reset) at rows
  rw [←east] at rows
  obtain ⟨t,free,domain,mem,keep⟩ := retireReversed_runs ptr rows (a.side_unique b) live small
  rw [a.reverse_reserve] at free
  have run : (prepareRows b).Runs start t (fixedCost+4670) start.size :=
    (Routine.seq_runs (win 8) go free).mono (by omega) (max_le le_rfl go.output_size)
  have keys : t.heap.keys = e.state.heap.keys \ (gone ∪ dead) := by
    rw [domain,de,hp];ext;simp;tauto
  have inside (i) (h : i ∈ dead) : i ∈ v.heap := mem _ (List.mem_toFinset.mp (de.symm ▸ h))
  have opened := moveBatch (g:=t.heap) batch (by
    intro i hit
    apply keep
    intro other
    apply a.separated other
    rw [west];exact hit)
  refine ⟨t,ys,m,gone,table,run,?_,keys,?_,?_,opened,opened.worklist,bill,
    opened_rows _ a.aligned opened⟩
  · obtain ⟨last,halt,trace,time,space,_,_,released,audit⟩ := RetireQueue.audit run
    refine ⟨last,halt,trace,time,space,?_⟩
    intro i hit
    apply (released i).mp
    apply audit i _ (by rw [←Finmap.mem_keys,keys];exact fun h => (Finset.mem_sdiff.mp h).2 hit)
    left
    rcases Finset.mem_union.mp hit with goneHit|deadHit
    · obtain ⟨z,mz,_,st⟩ := batch.freed _ goneHit
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
      have loc := (collect a.rows).symm.subset (List.mem_append_left _ mw)
      obtain ⟨row,lk⟩ := Finmap.mem_iff.mp st
      exact Finmap.mem_of_lookup_eq_some ((e.live w loc).2.stored _ _ lk)
    have h := Finmap.mem_keys.mpr (inside i deadHit)
    rw [hp] at h
    exact Finmap.mem_keys.mp (Finset.mem_sdiff.mp h).1
  · apply Finset.disjoint_left.mpr
    intro i h k
    have live := Finmap.mem_keys.mpr (inside i k)
    rw [hp] at live
    exact (Finset.mem_sdiff.mp live).2 h
  intro i off
  refine (keep i ?_).trans (away _ off)
  intro hit
  obtain ⟨z,mz,m⟩ := List.mem_flatMap.mp hit
  obtain ⟨w,mw,_,rfl⟩ := mem_side.mp mz
  exact off (List.mem_flatMap.mpr ⟨w,mw,m⟩)

end DCH.Unified.Merger.TwoPhaseEngine
