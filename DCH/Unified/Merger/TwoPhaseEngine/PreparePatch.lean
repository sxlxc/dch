module
public import DCH.Unified.Merger.TwoPhaseEngine.PatchBank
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


open TaggedLane ColumnRay MergerBands RetireQueue SideQueue Opening

def preparePatchRoutine (b : Bool) : WideCode :=
  Banks.join (prepareRows b) readPatch (port 27)

def taggedPorts (e : EngineInput τ scan) :=
  ((e.state.put (port 31) (.ptr scan.patch.west.node)).put (port 30) (.ptr scan.patch.east.node)).reg

def taggedStart (e : EngineInput τ scan) : WideState :=
  Banks.store (routeStart e).reg (taggedPorts e) e.state.heap

/-- The left bank opens and retires rows. The right bank receives the
same heap, reads the exclusive stop and builds the padded patch. -/
theorem EngineInput.prepareTagged_runs (e : EngineInput τ scan)
    (src : (scan.data.lane b).map Loc.point = DisjointCore.source J G b)
    (tagged : ∃ j, Tagged e.frame (scan.data.lane b) j) (legal : J.Legal) :
    let start := taggedStart e
    let peak := e.state.size + C_col_space*(3+xs.length)
    let dead := ((stream true e.rows).flatMap SiteData.ids).toFinset
    ∃ (t : Opening.Mem) (y : State) (ys : List SiteData), ∃ m gone table h o q k,
      let out := Banks.store t.reg y.reg y.heap
      (preparePatchRoutine b).Runs start out k peak ∧
      WideAudit (preparePatchRoutine b) start out k peak ∧
      ReleasesAll (prepareRows b) (routeStart e) t (fixedCost+4670)
        e.state.size (gone ∪ dead) ∧
      Split y.heap o t.heap ∧ Padded y scan.patch.rows q o ∧
      Split t.heap h e.frame ∧ h.keys = (ys.flatMap SiteData.ids).toFinset ∧
      (ys.flatMap SiteData.ids).Nodup ∧ Worklist t.heap ys ∧
      Batch t.heap table 32 ((stream false e.rows).map reset) ys m gone ∧
      k + reserve (2+xs.length) q + archiveReserve ys ≤
        archiveReserve e.toSlab.sites + surcharge m + fixedCost + 4673 +
          TaggedBuild.rate*(3+xs.length) ∧
      ∃ hist, List.Forall₂ (HistoricalRow τ e.view (scan.x.family τ (!b)))
        e.w.faces.part.live.bands hist ∧ stream false hist = ys ∧
        stream true hist = (stream true e.rows).map reset := by
  intro start peak dead
  obtain ⟨t,ys,m,gone,table,h,prep,release,part,keys,nd,work,batch,paid,hist,al,fw,bw,_⟩ := e.prepared
  let v : State := ⟨taggedPorts e,t.heap⟩
  have west : v.reg (port 31) = .ptr scan.patch.west.node := by
    simp [v,taggedPorts,Store.put,Fusion.ports (i:=31) (j:=30) (by decide)]
  have east : v.reg (port 30) = .ptr scan.patch.east.node := by simp [v,taggedPorts,Store.put]
  obtain ⟨j,path⟩ := tagged
  have full : Tagged v.heap (scan.data.lane b) j := by
    apply path.move
    intro q m
    obtain ⟨_,_,eq⟩ := List.append_of_mem m
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path eq
    exact lookup_same (included part.eq part.sep) (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨y,o,q,n,build,split,tree,bill⟩ := readTaggedPatch_runs (t:=v) full src legal west east
  have limited : v.size ≤ e.state.size := prep.output_size
  have run := (Banks.runs (port 27) prep build).mono le_rfl
    (show _ ≤ peak from max_le (Nat.le_add_right ..) (Nat.add_le_add_right limited _))
  exact ⟨t,y,ys,m,gone,table,h,o,q,_,run,wide_audit run,release,split,tree,part,keys,nd,
    work,batch,by rw [paid];omega,hist,al,fw,bw⟩

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

def patchPorts (e : UnifiedInput τ scan) :=
  ((e.state.put (port 31) (.ptr scan.patch.west.node)).put (port 30) (.ptr scan.patch.east.node)).reg

def preparePatchStart (e : UnifiedInput τ scan) : WideState :=
  Banks.store (routeStart e.work).reg (patchPorts e) e.state.heap

theorem UnifiedInput.preparePatch_runs (e : UnifiedInput τ scan) (legal : J.Legal) :
    let start := preparePatchStart e
    let peak := e.state.size + C_col_space*(3+xs.length)
    let dead := ((stream true e.rows).flatMap SiteData.ids).toFinset
    ∃ (t : Opening.Mem) (y : State) (ys : List SiteData), ∃ m gone table h o q k,
      let out := Banks.store t.reg y.reg y.heap
      (preparePatchRoutine b).Runs start out k peak ∧
      WideAudit (preparePatchRoutine b) start out k peak ∧
      ReleasesAll (prepareRows b) (routeStart e.work) t (fixedCost+4670)
        e.state.size (gone ∪ dead) ∧
      Split y.heap o t.heap ∧ Padded y scan.patch.rows q o ∧
      Split t.heap h e.frame ∧ h.keys = (ys.flatMap SiteData.ids).toFinset ∧
      (ys.flatMap SiteData.ids).Nodup ∧ Worklist t.heap ys ∧
      Batch t.heap table 32 ((stream false e.rows).map reset) ys m gone ∧
      k + reserve (2+xs.length) q + archiveReserve ys ≤
        archiveReserve e.toSlab.sites + surcharge m + fixedCost + 4673 +
          TaggedBuild.rate*(3+xs.length) ∧
      ∃ hist, List.Forall₂ (HistoricalRow τ e.view (scan.x.family τ (!b)))
        e.w.faces.part.live.bands hist ∧ stream false hist = ys ∧
        stream true hist = (stream true e.rows).map reset := by
  exact e.work.prepareTagged_runs (e.outside.lanes b).1 (e.outside.lanes b).2.1 legal

end DCH.Unified.Merger.TwoPhaseEngine
