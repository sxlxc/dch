module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossRows
import Mathlib.Tactic

/-! The fresh headers point to the canonical four locators of the emitted crossing. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


theorem placed_owner (alloc : Alloc q c k ids)
    (m : z ∈ (CrossingWire.sideSites ctx.items d).map
      (Indexing.allocated c.plan.jobs ids)) :
    ∃ j ∈ c.plan.jobs, ∃ i, z = j.site.assign (j.owner i) := by
  obtain ⟨_,ma,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,mit,rfl⟩ := List.mem_map.mp ma
  have hit := Indexing.in_jobs ctx.batch.order c.plan.frame (List.mem_filter.mp mit).1
  obtain ⟨j,mj,i,_,e,_,eq⟩ := alloc.assignment hit
  exact ⟨j,mj,i,by rw [eq,e]⟩

theorem new_crossing (m : j ∈ c.plan.jobs) (i : ℕ) :
    Crossing job.data (j.site.assign (j.owner i)) := by
  obtain ⟨old,mo,rfl⟩ := List.mem_map.mp m
  have mem := ctx.batch.order.members old mo
  have one := Indexing.job_sites ctx.batch.order c.plan.frame
  have now := List.mem_map_of_mem (f:=Job.site)
    (List.mem_map_of_mem (f:=rebind c.plan.frame) mo)
  unfold reheader at one
  rw [one] at now
  obtain ⟨it,mi,eq⟩ := List.mem_map.mp now
  obtain ⟨ma,mb,mc,md⟩ := (ctx.batch.marks it mi).lanes
  have a := Indexing.in_all ma
  have b := Indexing.in_all mb
  have c := Indexing.in_all mc
  have e := Indexing.in_all md
  change it.site = old.site at eq
  change Crossing job.data (old.site.assign (old.owner i))
  rw [←eq]
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · constructor <;> cases s : it.edges.east <;>
      simp [SiteData.assign,CrossingWire.Item.site,
        CrossingWire.Edges.site,CrossingWire.Edges.source,s,a,b,c,e]
  · constructor <;> cases s : it.edges.east <;>
      simp [SiteData.assign,CrossingWire.Item.site,
        CrossingWire.Edges.site,CrossingWire.Edges.target,s,a,b,c,e]
  intro o own
  cases Option.some.inj own
  exact ⟨mem List.mem_cons_self,mem (.tail _ List.mem_cons_self),
    mem (.tail _ (.tail _ List.mem_cons_self)),mem (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
