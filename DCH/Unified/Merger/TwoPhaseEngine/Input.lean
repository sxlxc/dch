module
public import DCH.Unified.Merger.TwoPhaseEngine.Link
public import DCH.Unified.Merger.TwoPhaseEngine.Plan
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

open WindowQueue CutList RetireQueue
open ArchivePath (both_eq)

def loadHeaders (h : Heap) (ids : List ℕ) (base : State) : State :=
  ⟨fun j => if j.val < 32 then ((ids[j.val-5]?).map Word.ptr).getD .nil else base.reg j,h⟩

theorem loaded_headers (h : Heap) (ids : List ℕ) (base : State) (len : ids.length ≤ 24) :
    Loaded (low (loadHeaders h ids base)) headerPorts ids ∧
    saved (loadHeaders h ids base) = saved base := by
  constructor
  · unfold Loaded
    apply List.ext_getElem
    · simp [headerPorts];omega
    intro i li ri
    have lt : i < 24 := by simpa [headerPorts] using li
    rw [List.getElem_map, Fusion.reg_low]
    have eq : (port headerPorts[i]).val = i+5 := by
      change headerPorts[i].val = _
      simp only [headerPorts,List.getElem_ofFn]
    simp only [loadHeaders]
    erw [eq,ite_eq_left (show i+5 < 32 by omega),Nat.add_sub_cancel]
    by_cases m : i < ids.length
    · rw [List.getElem_append_left (by simpa using m),List.getElem_map,List.getElem?_eq_getElem m]
      rfl
    rw [List.getElem_append_right (by simp;omega),List.getElem_replicate,
      List.getElem?_eq_none (by omega)]
    rfl
  funext i
  rw [Fusion.reg_saved,Fusion.reg_saved]
  have h32 : 32 ≤ CertRefine.Color.R := by unfold CertRefine.Color.R;omega
  exact ite_eq_right (show ¬ (slot i).val < 32 by change ¬ CertRefine.Color.R+i.val < 32;omega)

/-- Queue operations need only the live state and its separation proof. -/
structure EngineInput (τ : Params) (scan : StageSource r I J K G b flip p xs f)
    extends Slab τ scan where
  state : DisjointCoreTwoPhase.State
  head : (low state).reg 1 = front (toSlab.sites.map SiteData.addr)
  queue : WindowQueue.Rows state.heap toSlab.sites
  live : ∀ z ∈ toSlab.sites, z.owner = none ∧ ClosedSite scan.x state.heap z
  zero : saved state (arg 9) = .nil
  owned : Heap
  frame : Heap
  split : Split state.heap owned frame
  keys : owned.keys = (toSlab.sites.flatMap SiteData.ids).toFinset

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

theorem Slab.linked_input (a : Slab τ (ofScan scan)) :
    ∃ e : EngineInput τ (ofScan scan), e.toSlab = a ∧
      ∃ old, Graph scan.x r old ∧ Linked old e.state.heap (a.sites.map SiteData.addr) ∧
      let t := loadHeaders old (a.sites.map SiteData.addr) (SearchBounds.phaseView scan.t)
      linkRoutine.Runs t e.state 123 t.size := by
  obtain ⟨h,g,_⟩ := a.closed
  have ready := a.ready g
  have sub : a.sites.map SiteData.addr ⊆ scan.x.both.map SiteData.addr := by
    intro i m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have mem := (collect a.rows).subset mz
    rcases List.mem_append.mp mem with m|m
    · exact List.mem_map_of_mem (both_mem (a.archive m).1)
    exact List.mem_map_of_mem (both_mem (a.archive m).1)
  have nd : (a.sites.map SiteData.addr).Nodup := by
    have uniq := ArchivePath.unique g
    rw [both_eq] at uniq
    have sub := (a.stream_sub false).append (a.stream_sub true)
    apply ((collect a.rows).map _).nodup_iff.mpr
    apply (sub.map _).nodup
    have simple := (((scan.x.serial_perm false).append (scan.x.serial_perm true)).map
      SiteData.addr).nodup_iff.mpr uniq
    cases b
    · exact ((List.perm_append_comm (l₁:=scan.x.serial false)
        (l₂:=scan.x.serial true)).map SiteData.addr).nodup_iff.mp simple
    exact simple
  obtain ⟨load,save⟩ := loaded_headers h (a.sites.map SiteData.addr) (SearchBounds.phaseView scan.t)
    (by simpa [Slab.sites] using a.small)
  obtain ⟨t,run,log,ptr,keep⟩ := linkRoutine_runs load nd (by
    intro i m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,lk⟩ := (ready z mz).header
    exact Finmap.mem_of_lookup_eq_some lk)
  have same : Contents scan.x h t.heap := by
    intro i m
    exact log.away _ (fun hit => (content_off g m).2.2 (by rw [both_eq];exact sub hit))
  have live : ∀ z ∈ a.sites, z.owner = none ∧ ClosedSite scan.x t.heap z := by
    intro z m
    rcases List.mem_append.mp ((collect a.rows).subset m) with hit|hit <;>
      exact ⟨(a.archive hit).2.1,same.closed g (both_mem (a.archive hit).1)⟩
  have queue := log.result ready rfl
  obtain ⟨own,frag,_⟩ := queue_fragment queue a.unique live
  obtain ⟨frame,sp,_⟩ := DisjointCoreFront.separate frag.read
  refine ⟨⟨a,t,ptr,queue,live,?_,own,frame,sp,?_⟩,rfl,h,g,log,run⟩
  · obtain ⟨_,_,_,_,_,wait,_⟩ := scan.handoff.split
    rw [keep,save];exact wait.zero
  ext i;rw [Finmap.mem_keys,frag.mem,List.mem_toFinset]

end DCH.Unified.Merger.TwoPhaseEngine
