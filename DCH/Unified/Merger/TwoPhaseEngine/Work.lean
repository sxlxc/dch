module
public import DCH.Unified.Merger.TwoPhaseEngine.Unified
public import DCH.Unified.Merger.TwoPhaseEngine.Handoff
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
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open RetireQueue SideQueue Opening

/-- The queue projection keeps the actual machine state and both heap factors. -/
def UnifiedInput.work (e : UnifiedInput τ scan) : EngineInput τ (ofScan scan) := by
  refine ⟨e.toSlab,e.state,e.head,?_,?_,?_,e.owned,e.frame,e.split,e.keys⟩
  · apply Cursor.moveRows e.queue
    intro i m
    apply lookup_same (fun _ _ => e.split.read)
    rw [←Finmap.mem_keys,e.keys,List.mem_toFinset]
    exact (Cursor.subkeys _).subset m
  · intro z m
    refine ⟨(e.toSlab.original m).2,closed_transfer (e.live _ m) ?_⟩
    intro i hit
    exact lookup_same (fun _ _ => e.split.read) (content_live (e.live _ m) hit)
  obtain ⟨_,_,_,_,_,wait,_⟩ := scan.handoff.split
  rw [e.bank]
  change saved (SearchBounds.phaseView scan.s) (DisjointCoreTwoPhase.cell 9) = .nil
  rw [SearchBounds.read,←scan.scan.kept.saved,←SearchBounds.read]
  exact wait.zero

/-- Physical disposal of a single old reverse record, with the exterior untouched. -/
theorem UnifiedInput.release (e : UnifiedInput τ scan) {z : SiteData}
    (m : z ∈ stream true e.rows) :
    let a := e.state.put (port 0) (.ptr z.addr)
    ∃ t, releaseReverse.Runs a t 390 a.size ∧ Hardware.Audited releaseReverse a t 390 a.size ∧
      (∀ i ∈ z.ids, i ∉ t.heap) ∧ (∀ i ∉ z.ids, t.heap.lookup i = e.state.heap.lookup i) ∧
      CertRefine.Seed.Contains e.frame t.heap := by
  obtain ⟨t,run,log,gone,away⟩ := e.work.release m
  refine ⟨t,run,log,gone,away,?_⟩
  intro i row lk
  have off : i ∉ e.owned := fun hit => e.split.sep i hit (Finmap.mem_of_lookup_eq_some lk)
  have dis : i ∉ z.ids := by
    intro hit
    apply off
    rw [←Finmap.mem_keys,e.keys,List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨z,(collect e.rows).symm.subset (List.mem_append_right _ m),hit⟩
  rw [away _ dis,show e.work.state.heap = _ from e.split.eq,Finmap.lookup_union_right off,lk]

theorem UnifiedInput.prepare (e : UnifiedInput τ scan) :
    let start := routeStart e.work
    let dead := ((stream true e.rows).flatMap SiteData.ids).toFinset
    ∃ t ys m gone table h, (prepareRows b).Runs start t (fixedCost+4670) start.size ∧
      ReleasesAll (prepareRows b) start t (fixedCost+4670) start.size (gone ∪ dead) ∧
      Split t.heap h e.frame ∧ Exterior e.toSlab e.frame ∧
      h.keys = (ys.flatMap SiteData.ids).toFinset ∧
      (ys.flatMap SiteData.ids).Nodup ∧ Worklist t.heap ys ∧
      Batch t.heap table 32 ((stream false e.rows).map reset) ys m gone ∧
      archiveReserve ys = archiveReserve e.toSlab.sites + surcharge m ∧
      ∃ hist, List.Forall₂ (HistoricalRow τ e.view (scan.x.family τ (!b)))
        e.w.faces.part.live.bands hist ∧ stream false hist = ys ∧
        stream true hist = (stream true e.rows).map reset := by
  obtain ⟨t,ys,m,gone,table,h,run,audit,part,keys,nd,work,batch,paid,hist,al,fw,bw,_⟩ :=
    e.work.prepared
  exact ⟨t,ys,m,gone,table,h,run,audit,part,e.outside,keys,nd,work,batch,paid,hist,al,fw,bw⟩

end DCH.Unified.Merger.TwoPhaseEngine
