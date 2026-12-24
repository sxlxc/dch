module
public import DCH.Unified.Merger.TwoPhaseEngine.OpeningTable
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
open SideQueue Opening DCH.Unified.JoinDelete

def openStationary (b : Bool) : Routine R_win 10 :=
  .seq (win 8) SideQueue.routine (.seq (win 8) (activate (!b))
    (.seq (win 8) (rCopy (win (SideQueue.head b)) (Handoff.cell 8)) (loop (!b))))

theorem Slab.separated (a : Slab τ scan) :
    List.Disjoint ((side a.sites b).flatMap SiteData.ids)
      ((side a.sites (!b)).flatMap SiteData.ids) := by
  have nd : ((side a.sites false ++ side a.sites true).flatMap SiteData.ids).Nodup := by
    rw [((side_perm a.sites).flatMap_right SiteData.ids).nodup_iff,List.flatMap_map]
    exact a.unique
  rw [List.flatMap_append] at nd
  have dis := (List.nodup_append.mp nd).2.2
  cases b
  · exact fun _ m n => dis _ m _ n rfl
  exact fun _ m n => dis _ n _ m rfl

/-- Only stationary sites enter the opening loop. Its exact reserve
increase is visible, including any suspension move charges. -/
theorem EngineInput.openStationary_runs (e : EngineInput τ scan) :
    let a := e.toSlab
    let start := routeStart e
    ∃ t ys m gone table, (openStationary b).Runs start t 4667 start.size ∧
      ReleasesAll (openStationary b) start t 4667 start.size gone ∧
      t.heap.keys = e.state.heap.keys \ gone ∧
      (∀ i ∉ a.sites.flatMap SiteData.ids, t.heap.lookup i = e.state.heap.lookup i) ∧
      Batch t.heap table 32 ((stream false a.rows).map reset) ys m gone ∧
      WindowQueue.Rows t.heap ((stream true a.rows).map reset) ∧ Worklist t.heap ys ∧
      t.reg (Handoff.cell 8) = first (side a.sites b) ∧
      (∀ z ∈ side a.sites b, z.owner = none ∧ CutList.ClosedSite scan.x t.heap z) ∧
      archiveReserve ys = archiveReserve (stream false a.rows) + surcharge m ∧ NullTable table := by
  intro a start
  obtain ⟨v,run,log,heads,queues,high⟩ := e.route
  obtain ⟨q,act,hp,ready,stay⟩ := activate_runs_preserving_extra heads (!b)
  have input : Queue q.heap (!b) (side a.sites (!b)) := hp.symm ▸ queues _
  have small : (side a.sites (!b)).length ≤ 32 := by
    rw [side,List.length_map]
    apply (List.length_filter_le _ _).trans
    simpa [Slab.sites] using a.small.trans (show 24 ≤ 32 by decide)
  let w := q.put (Handoff.cell 8) (q.reg (win (SideQueue.head b)))
  have save := rCopy_runs q (win (SideQueue.head b)) (Handoff.cell 8)
  have zero : w.reg (Handoff.cell 9) = .nil :=
    (Function.update_of_ne (mt Handoff.cells.mp (by decide : (9 : Fin 35) ≠ 8)) ..).trans ready.ready.zero
  have ptr : w.reg (win 0) = first (side a.sites (!b)) :=
    by simp only [w,Store.put,Function.update_of_ne (Handoff.apart (i:=0) (by decide) 8)];exact ready.current
  obtain ⟨t,ys,m,gone,work,keep,batch,eff⟩ := loop_runs (s:=w) input small zero ptr
  change Effect q.heap t.heap _ _ at eff
  have call : (openStationary b).Runs start t 4667 start.size :=
    (Routine.seq_runs (win 8) run (Routine.seq_runs (win 8) act
      (Routine.seq_runs (win 8) save work))).mono le_rfl
      (max_le le_rfl (max_le run.output_size (max_le (act.output_size.trans run.output_size)
        (act.output_size.trans run.output_size))))
  have keys : t.heap.keys = e.state.heap.keys \ gone := by rw [eff.domain,hp,log.keys]
  have sub : (side a.sites (!b)).flatMap SiteData.ids ⊆ a.sites.flatMap SiteData.ids := by
    intro i hit
    obtain ⟨z,mz,h⟩ := List.mem_flatMap.mp hit
    obtain ⟨w,mw,_,rfl⟩ := mem_side.mp mz
    exact List.mem_flatMap.mpr ⟨w,mw,h⟩
  have west := a.route_order false
  have east := a.route_order true
  simp only [Bool.false_eq_true,ite_false,ite_true] at west east
  rw [west] at batch
  refine ⟨t,ys,m,gone,_,call,?_,keys,?_,batch,?_,batch.worklist,?_,?_,?_,?_⟩
  · obtain ⟨last,halt,trace,time,space,_,_,released,audit⟩ := RetireQueue.audit call
    refine ⟨last,halt,trace,time,space,?_⟩
    intro i hit
    have mem := (eff.owned i hit).1
    rw [←Finmap.mem_keys,hp,log.keys] at mem
    apply (released i).mp
    apply audit i (.inl (Finmap.mem_keys.mp mem))
    rw [←Finmap.mem_keys,keys]
    exact fun h => (Finset.mem_sdiff.mp h).2 hit
  · intro i off
    rw [eff.keep i (mt (@sub i) off),hp,log.away]
    intro m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact off (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩)
  · rw [←east]
    apply Cursor.moveRows (log.newRows b)
    intro i mem
    rw [eff.keep i (a.separated ((Cursor.subkeys _).subset mem)),hp]
  · rw [keep.saved];simp [w,Store.put,ready.heads,first,a]
  · intro z mz
    obtain ⟨plain,cl⟩ := e.routed_live log b z mz
    refine ⟨plain,RetireQueue.move_closed cl ?_⟩
    intro i hit
    rw [eff.keep i (a.separated (List.mem_flatMap.mpr ⟨z,mz,hit⟩)),hp]
  · rw [batch.reserve]
    simp only [archiveReserve,List.map_map]
    rfl
  intro n
  have slotNil (i : Fin 4) : w.reg (Opening.slot n i) = .nil := by
    have h := opening_slot_after n i
    have ne : Opening.slot n i ≠ Handoff.cell 8 := fun eq =>
      (show ¬CertRefine.Color.R + 35 ≤ (Handoff.cell 8).val by
        change ¬_ ≤ CertRefine.Color.R + 8; omega) (eq ▸ h)
    exact (Function.update_of_ne ne ..).trans ((stay _ h).trans (high _ (opening_slots_high.trans h)))
  simp [Opening.ends,slotNil]
end DCH.Unified.Merger.TwoPhaseEngine
