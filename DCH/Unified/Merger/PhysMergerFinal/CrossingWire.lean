module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Drain
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.QueueHandoff
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Archive

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical

/-- The event heap is the recursive insertion of the emitted rows.
Cache and locator lookups are witnessed in the retained frame. -/
structure Input (es : List Event) (d f : Heap) : Prop where
  split : (eventHeap es).Disjoint f
  dividersSeparate : d.Disjoint (eventHeap es ∪ f)
  keys : d.keys = (dividers es).toFinset
  unique : (dividers es).Nodup
  queue : QueueRows (eventHeap es) es
  rows : DividerRows d f es

structure Output (t : WireStore) (es : List Event) (d f : Heap)
    (d' c : Heap) (ps : List Item) : Prop where
  inventory : Inventory t d' c (eventHeap es ∪ f) ps
  originals : ItemsFor (eventHeap es ∪ f) d ps es
  dividerKeys : d'.keys = d.keys
  crossingRows : c.keys.card = 5*es.length
  exhausted : t.reg 0 = .nil
  eventFrame : Split (eventHeap es ∪ f) (eventHeap es) f
  dividerDomain : d'.keys = (dividers es).toFinset
  fields : PreservesFields d d'
  distinct : (dividers es).Nodup

theorem QueueRows.move {f g : Heap} {es : List Event} (a : QueueRows f es)
    (sub : ∀ i r, f.lookup i = some r → g.lookup i = some r) : QueueRows g es := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨sub _ _ a.1,a.2.1,a.2.2.1,ih a.2.2.2⟩

theorem wireCrossings_runs {es : List Event} {d f : Heap} (a : Input es d f) :
    let s := wireArgs (headE es) (d ∪ (eventHeap es ∪ f))
    ∃ t d' c ps, wireCrossingsRoutine.Runs s t (88*es.length+1)
      (s.size+5*es.length) ∧ Output t es d f d' c ps := by
  intro s
  have queue := a.queue.move (g:=eventHeap es ∪ f) (fun _ _ lk => TieBookWrapper.leftRead lk)
  have rows : DividerRows d (eventHeap es ∪ f) es := by
    intro e m
    obtain ⟨q,good,rd⟩ := a.rows e m
    exact ⟨q,good.move (fun _ _ lk => TieBookWrapper.rightRead a.split lk),rd⟩
  obtain ⟨t,d',c,ps,run,inv,key,⟨order,source⟩,stop⟩ :=
    loop_runs (Inventory.init (ev:=headE es) a.dividersSeparate) queue rows a.unique
      (by simp [wireArgs])
  simp only [List.nil_append] at inv
  have len : ps.length = es.length := by simpa using congrArg List.length order
  have originals : ItemsFor (eventHeap es ∪ f) d ps es := ⟨order,source⟩
  refine ⟨t,d',c,ps,by simpa only [wireStep_cost] using run,inv,originals,key,?_,stop,⟨rfl,a.split⟩,key.trans a.keys,
    inv.dividerPreservation originals a.keys,a.unique⟩
  rw [inv.allocated,List.toFinset_card_of_nodup inv.unique,addrs_count,len]

theorem Output.boxHead {t es d f d' c ps x js} (a : Output t es d f d' c ps)
    (jobs : ItemJobs x ps js) : t.reg 1 = DisjointCoreBack.boxHead js := by
  rw [DisjointCoreBack.boxHead,jobs.boxes]
  exact a.inventory.boxHead

theorem Output.siteHead {t es d f d' c ps} (a : Output t es d f d' c ps) (side : Bool) :
    t.reg (siteHeadReg side) = DisjointCoreCreate.Archive.top (sideSites ps side) :=
  (a.inventory.siteHead side).trans (sideSites_top ps side).symm

theorem Output.strip {t es d f d' c ps x js} (a : Output t es d f d' c ps)
    (jobs : ItemJobs x ps js) : DisjointCoreBack.strip (d' ∪ f) js = f := by
  apply strip_cover (rows_disjoint_union_right.mp a.inventory.disjoint).2
  · rw [jobs.boxes,boxIds_eq,a.originals.1]
    exact a.dividerDomain
  rw [jobs.boxes]
  exact a.inventory.boxUnique

theorem Output.wiring {t es d f d' c ps x js tab} (a : Output t es d f d' c ps)
    (jobs : ItemJobs x ps js)
    (nodesLive : ∀ b i, i ∈ DisjointCoreFront.nodes x b → i ∈ f)
    (indexed : ∀ v ∈ x.all, RoutedLoc f v (tab v))
    (loc : ∀ v ∈ x.all, Away x v.addr ∧ OutsideTable x tab v.addr)
    (idx : ∀ v ∈ x.all, Away x (tab v).addr) : Wiring x t.heap es js :=
  a.inventory.wiring jobs a.originals a.dividerDomain a.eventFrame.sep nodesLive indexed loc idx

theorem Output.hull_after_collect {t es d f d' c ps x js g qs rs}
    (a : Output t es d f d' c ps) (wire : Wiring x t.heap es js)
    (done : Drained es t.heap g qs rs) :
    let boxes := restrictRows g (dividers es)
    Split g boxes (c ∪ f) ∧ Hull.Boxes (c ∪ f) g js ∧ Hull.Boxes f (boxes ∪ f) js :=
  CrossingWire.hull_after_collect a.inventory a.dividerDomain a.eventFrame.sep a.distinct wire done

theorem Output.collect_runs {t es d f d' c ps x js s phy} (a : Output t es d f d' c ps)
    (wire : Wiring x t.heap es js) (queue : QueueInput s es t.heap phy) :
    ∃ u qs rs, bridgeQueueCoreRoutine.Runs (queueArgs s) u (queueWork es.length rs) (s.size+es.length) ∧
      Drained es t.heap u.heap qs rs ∧ Pending x u.heap js ∧ Hull.Boxes (c ∪ f) u.heap js := by
  obtain ⟨u,qs,rs,run,done⟩ := bridgeQueueCoreRoutine_runs queue
  exact ⟨u,qs,rs,run,done,pending_after_collect wire done,(a.hull_after_collect wire done).2.1⟩

#print axioms wireCrossings_runs

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
