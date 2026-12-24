module
public import DCH.Unified.Merger.TwoPhaseEngine.RestoreOrder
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


open WindowQueue SideQueue Opening MergerBands RetireQueue

def orderedOpen (b : Bool) : WideCode :=
  .seq (Fin.castAdd R_tp (win 8))
    (RegisterMap.program saveRoutine (Banks.right R_win R_tp))
    (Banks.join (openStationary b) linkRoutine (port 27))

def orderStart (e : EngineInput τ scan) := Banks.store (routeStart e).reg e.state.reg e.state.heap

structure OpenOrder (e : EngineInput τ scan) (t : Opening.Mem) (y : State)
    (hist : List (Bool × SiteData)) (m : ℕ) (gone : Finset ℕ) : Prop where
  aligned : List.Forall₂ (HistoricalRow τ e.view (scan.x.family τ (!b)))
    e.w.faces.part.live.bands hist
  ids : (hist.map Prod.snd).map SiteData.addr = e.toSlab.ids
  order : Linked t.heap y.heap e.toSlab.ids
  keys : y.heap.keys = e.state.heap.keys \ gone
  away : ∀ i ∉ e.toSlab.footprint, y.heap.lookup i = e.state.heap.lookup i
  work : Worklist y.heap (hist.map Prod.snd)
  head : (low y).reg 1 = front e.toSlab.ids
  keep : saved y = saved e.state
  opened : ∃ table, Batch t.heap table 32 ((stream false e.rows).map reset) (stream false hist) m gone
  cursorTable : ∃ table, NullTable table ∧
    Batch t.heap table 32 ((stream false e.rows).map reset) (stream false hist) m gone
  reverse : stream true hist = (stream true e.rows).map reset
  live : ∀ z ∈ stream true hist, z.owner = none ∧ CutList.ClosedSite scan.x t.heap z
  bill : archiveReserve (stream false hist) = archiveReserve (stream false e.rows) + surcharge m

/-- Preserve every reverse header until it is consumed in historical order.
The second bank reads the original list before the first bank separates it. -/
theorem EngineInput.orderedOpen_runs (e : EngineInput τ scan) :
    ∃ t y hist m gone, let out := Banks.store t.reg y.reg y.heap
      (orderedOpen b).Runs (orderStart e) out 4942 e.state.size ∧
      WideAudit (orderedOpen b) (orderStart e) out 4942 e.state.size ∧
      ReleasesAll (openStationary b) (routeStart e) t 4667 e.state.size gone ∧
      OpenOrder e t y hist m gone := by
  obtain ⟨u,save,hp,load,keep⟩ := e.save_runs
  obtain ⟨t,ys,m,gone,table,go,rel,domain,off,batch,rev,work,_,live,bill,empty⟩ :=
    e.openStationary_runs
  obtain ⟨hist,align,fw,bw,_⟩ := opened_rows e.w.faces.part.live e.aligned batch
  have ids : (hist.map Prod.snd).map SiteData.addr = e.toSlab.ids := by
    apply historical_ids e.aligned align
    intro d
    cases d
    · rw [fw,batch.addresses,List.map_map];rfl
    rw [bw,List.map_map];rfl
  have ready : ∀ z ∈ hist.map Prod.snd, Available t.heap z := by
    intro z mz
    have hit := (collect hist).subset mz
    rw [fw,bw] at hit
    exact (List.mem_append.mp hit).elim (work_available work z) (reverse_available rev z)
  have mem : ∀ i ∈ e.toSlab.ids, i ∈ t.heap := by
    rw [←ids]
    intro i mi
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
    obtain ⟨_,_,_,_,_,_,_,rd,_⟩ := ready _ mz
    exact Finmap.mem_of_lookup_eq_some rd
  let a : State := ⟨u.reg,t.heap⟩
  obtain ⟨y,link,log,head,bank⟩ := linkRoutine_runs (s:=a) load e.toSlab.distinct mem
  have first := Banks.right_runs (a:=(routeStart e).reg) save
  rw [hp] at first
  have tail := Banks.runs (port 27) go link
  have call := (Routine.seq_runs (Fin.castAdd R_tp (win 8)) first tail).mono le_rfl
    (max_le le_rfl (max_le le_rfl go.output_size))
  have same : side e.toSlab.sites b = _ := e.toSlab.route_order true
  rw [same] at live
  refine ⟨t,y,hist,m,gone,call,wide_audit call,rel,align,ids,log,log.keys.trans domain,
    fun i mi => (log.away i (fun hit => mi (e.toSlab.subIds hit))).trans (off _ mi),
    restore_work (ids.symm ▸ log) ready,head,bank.trans keep,⟨_,fw.symm ▸ batch⟩,
    ⟨_,empty,fw.symm ▸ batch⟩,bw,?_,?_⟩
  · rw [bw];exact live
  rw [fw];exact bill

end DCH.Unified.Merger.TwoPhaseEngine
