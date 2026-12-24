module
public import DCH.Unified.Merger.TwoPhaseEngine.Contiguous
public import DCH.Unified.Merger.TwoPhaseEngine.Exterior
public import DCH.Unified.Merger.TwoPhaseEngine.SweepDomain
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

open CutList WindowQueue RetireQueue

/-- The queue, both tagged lanes, archives and caller use one physical store.
The scan indexes the historical data and the footprint before relinking. -/
structure UnifiedInput (τ : Params) (scan : ReachableScan D r I J K G u b flip p xs f s)
    extends Slab τ (ofScan scan) where
  contiguous : ∃ pre post, SpineCore.spine scan.x = pre ++ (toSlab.sites ++ post)
  state : DisjointCoreTwoPhase.State
  owned : Heap
  frame : Heap
  split : Split state.heap owned frame
  keys : owned.keys = toSlab.footprint.toFinset
  domain : state.heap.keys = scan.s.heap.keys
  same : ∀ i ∉ scan.x.both.map SiteData.addr, state.heap.lookup i = scan.s.heap.lookup i
  queue : WindowQueue.Rows owned toSlab.sites
  detached : ∀ z ∈ toSlab.sites, ∃ w, owned.lookup z.addr = some (siteRow z .nil .nil .nil .nil w)
  live : ∀ z ∈ toSlab.sites, ClosedSite scan.x owned z
  head : (low state).reg 1 = front toSlab.ids
  bank : saved state = saved (SearchBounds.phaseView scan.s)
  outside : Exterior toSlab frame

theorem Slab.unify (a : Slab τ (ofScan scan))
    (cut : ∃ pre post, SpineCore.spine scan.x = pre ++ (a.sites ++ post)) :
    ∃ e : UnifiedInput τ scan, e.toSlab = a ∧
      ∃ start : DisjointCoreTwoPhase.State, Layout a start.heap ∧ linkRoutine.Runs start e.state 123 start.size ∧
        Hardware.Audited linkRoutine start e.state 123 start.size := by
  obtain ⟨g,L⟩ := a.layout
  let start := loadHeaders g a.ids (SearchBounds.phaseView scan.s)
  obtain ⟨load,save⟩ := loaded_headers g a.ids (SearchBounds.phaseView scan.s)
    (by simpa [ids,sites] using a.small)
  obtain ⟨t,run,log,head,bank⟩ := linkRoutine_runs load a.distinct (by
    intro i m
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,lk⟩ := (L.ready z n).header
    exact Finmap.mem_of_lookup_eq_some lk)
  have away (i) (m : i ∉ scan.x.both.map SiteData.addr) : t.heap.lookup i = g.lookup i :=
    log.away _ fun n => m (a.header_sub n)
  have live (z) (m : z ∈ a.sites) := a.move_site (a.original m).1 (L.live z m) away
  have rows := log.result L.ready rfl
  obtain ⟨o,frag,_⟩ := queue_fragment rows a.unique (x:=scan.x)
    (fun z m => ⟨(a.original m).2,live z m⟩)
  obtain ⟨frame,sp,fixed⟩ := DisjointCoreFront.separate frag.read
  have localRead (i) (n : i ∈ a.footprint) : o.lookup i = t.heap.lookup i :=
    (lookup_same frag.read ((frag.mem _).mpr n)).symm
  have exterior : Exterior a frame := L.exterior_frame (by
    intro i off
    exact (fixed _ (by rw [Finmap.mem_keys,frag.mem];exact off)).trans
      (log.away _ fun m => off (a.subIds m)))
  refine ⟨⟨a,cut,t,o,frame,sp,?_,log.keys.trans L.keys,fun i m => (away i m).trans (L.away i m),
    Cursor.moveRows rows (fun _ m => localRead _ ((Cursor.subkeys _).subset m)),?_,?_,
    head,bank.trans save,exterior⟩,rfl,start,L,run,Hardware.audited run⟩
  · ext i
    rw [Finmap.mem_keys,frag.mem,List.mem_toFinset]
    rfl
  · intro z m
    have hit : z.addr ∈ a.ids := List.mem_map_of_mem m
    obtain ⟨w,rd⟩ := log.rows _ hit _ (L.detached _ m)
    refine ⟨w,(localRead _ (a.subIds hit)).trans (rd.trans ?_)⟩
    congr 1;funext i;fin_cases i <;> rfl
  exact fun z m => move_closed (live z m) fun _ hit => localRead _ (List.mem_flatMap.mpr ⟨z,m,hit⟩)

theorem unifiedInput_exists (scan : ReachableScan D r I J K G u b flip p xs f s) :
    ∀ᶠ τ in levels, Nonempty (UnifiedInput τ scan) := by
  filter_upwards [slab_exists scan,slab_contiguous scan] with τ h cut
  obtain ⟨e,_⟩ := h.some.unify (cut _)
  exact ⟨e⟩

theorem singleton_unified (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      ∃ e : UnifiedInput τ scan, scan.patch.rows.map ColumnRay.key = [0,0] ∧
        (∃ z ∈ stream true e.rows, z.inner = [] ∧ z.addr ∈ e.owned ∧ z.addr ∉ e.frame) ∧
        ¬ RightSweep τ scan.patch.rows e.w.faces.part.live.cuts := by
  obtain ⟨D,r,u,f,s,scan,info⟩ := singleton_sweep_domain p
  refine ⟨D,r,u,f,s,scan,?_⟩
  filter_upwards [info,unifiedInput_exists scan,padding_alternates (single_delete p)
    (tail:=[]) rfl] with τ many input alt
  obtain ⟨e⟩ := input
  obtain ⟨g,z,edge,gate,top,mem,arc⟩ := alt.witness
  have pos := (forced (A:=painted τ (single p) ∅) e.fr rfl rfl e.old edge gate top mem arc).1
  rw [←e.count] at pos
  obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  have n := (collect e.rows).symm.subset (List.mem_append_right _ m)
  have here : y.addr ∈ e.owned := by
    rw [←Finmap.mem_keys,e.keys,List.mem_toFinset]
    exact e.toSlab.subIds (List.mem_map_of_mem n)
  exact ⟨e,guard_keys scan,⟨y,m,(reverse_descriptor e.aligned y m).2.2.1,here,e.split.sep _ here⟩,
    (many.2 e.toSlab).2⟩

end DCH.Unified.Merger.TwoPhaseEngine
