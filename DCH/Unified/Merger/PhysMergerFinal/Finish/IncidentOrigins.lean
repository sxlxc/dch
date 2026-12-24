module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentJobs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchOrigin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceLogical
import Mathlib.Tactic

/-! Follow the refreshed left-source slot to the unique new owner of each saved bridge. -/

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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open GraphRows
namespace OwnerPatch
variable {x : Data} {o z : OwnerRec} {v : Saved} {data base placed : Heap} {tab : IncidentTable}
  {key : Key} {dest : Map} {name : Name}

theorem equal_addr (nd : x.bodyIds.Nodup) (a : o ∈ owners x) (b : z ∈ owners x)
    (e : o.addr = z.addr) : o = z := by
  obtain ⟨s,m,old⟩ := List.mem_filterMap.mp a
  obtain ⟨t,n,now⟩ := List.mem_filterMap.mp b
  have eq := site_eq nd m (owner_in (o:=o) old) n (e.symm ▸ owner_in (o:=z) now)
  subst t
  exact Option.some.inj (old.symm.trans now)

theorem left_unique (graph : Graph x root base) (logic : BareLogical x I K name)
    (a : o ∈ owners x) (b : z ∈ owners x)
    (e : o.leftSrc.addr = z.leftSrc.addr) : o = z := by
  apply owner_source_unique_before (d:=false) graph logic a b
  exact Indexing.graph_inj graph (Placement.ownerEnds graph _ a).2.2.1
    (Placement.ownerEnds graph _ b).2.2.1 e

theorem held (raw : Raw x root tab data) (a : o ∈ owners x) : o.addr ∈ data := by
  obtain ⟨s,m,own⟩ := List.mem_filterMap.mp a
  exact raw.live (.tail _ (List.mem_append_right _ (site_key m (owner_in (o:=o) own))))

theorem apart (raw : Raw x root tab data) (m : z ∈ owners x) (a : o ∈ owners x)
    (graph : Graph x root base) : o.leftSrc.addr ≠ z.addr := by
  obtain ⟨s,n,own⟩ := List.mem_filterMap.mp m
  have left := List.mem_map_of_mem (f:=Loc.addr) (Placement.ownerEnds graph _ a).2.2.1
  intro eq
  have both := (List.nodup_append.mp raw.unique_body).2.2
  exact both _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ left)))
    _ (site_key n (owner_in (o:=z) own)) eq

theorem path (raw : Raw x root tab data) (live : LiveGraph x root base placed tab)
    (m : o ∈ owners x) (start : v (Ticket.caption key.2 0) = .ptr o.leftSrc.addr) :
    route data v key.2 o.addr := by
  have mem := (Placement.ownerEnds live.graph _ m).2.2.1
  obtain ⟨r,rd,hit⟩ := raw.pointer _ mem
  refine ⟨_,_,_,_,start,rd,hit,raw.records _ mem,?_⟩
  exact (Indexing.OwnerPorts.ptr 2 o.addr).mpr
    ((Indexing.OwnerPorts.owner (live.owners _ mem) 2 o.addr).mpr ⟨_,m,rfl,rfl⟩)

def Refer (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (v : Saved) (key : Key) (o : OwnerRec) :=
  o ∈ owners x ∧ ∃ z, Ticket.Incident job key.1 z ∧ Ticket.Caption job v key.2 z ∧
    z.leftSrc.addr = o.leftSrc.addr ∧ z.rightSrc.addr = o.rightSrc.addr

theorem consistent (origin : Origin job x v dest) (land : Lands x v dest) :
    Consistent v dest := by
  intro i j a b eq
  obtain ⟨o,m,e⟩ := land i a
  obtain ⟨u,fu,cu,lu,_⟩ := origin.old i a o m e
  obtain ⟨w,fw,cw,lw,_⟩ := origin.old j b o m (e.trans eq)
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have same := left_unique live.graph post.logical.bare fu.mem fw.mem (lu.trans lw.symm)
  subst w
  obtain ⟨_,ru,au,bu⟩ := cu.owner
  obtain ⟨_,rw,aw,bw⟩ := cw.owner
  cases Option.some.inj (ru.symm.trans rw)
  exact ⟨au.trans aw.symm,bu.trans bw.symm⟩

end OwnerPatch
end DCH.Unified.Merger.PhysMergerFinal.Finish
