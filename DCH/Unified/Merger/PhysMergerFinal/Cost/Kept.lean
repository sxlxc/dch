module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBody
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TempPatch
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Total
import Mathlib.Tactic

/-! A query for a newly assigned owner cannot terminate on an undamaged old bridge. -/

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


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {c : Block.Records q}
namespace Body
variable (a' : Body q c)




open SpineFront
variable {o : OwnerRec} {A : Inputs}

theorem kept (m : o ∈ DisjointCoreFront.owners job.x)
    (safe : o ∉ damageOwners job.x job.lo job.a.pivot job.hi) :
    o ∈ DisjointCoreFront.owners job.data := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨z,mz,oz⟩ := List.mem_filterMap.mp m
  have off : ¬Sweep.Want job.x job.lo job.a.pivot job.hi (Extract.ids job.rows) z.addr := by
    rintro (hit|hit)
    · obtain ⟨w,mw,q,ow,bad,addr⟩ := ownerSites_iff.mp hit
      obtain rfl := WindowQueue.site_inj live.graph mz mw addr
      obtain rfl := Option.some.inj (oz.symm.trans ow)
      exact safe bad
    obtain ⟨w,mw,addr⟩ := List.mem_map.mp hit
    obtain rfl := WindowQueue.site_inj live.graph (post.plain _ mw).1 mz addr
    rw [(post.plain _ mw).2] at oz;contradiction
  have both : job.data.both = job.x.both.filter (fun z =>
      decide (¬ Sweep.Want job.x job.lo job.a.pivot job.hi (Extract.ids job.rows) z.addr)) := by
    simp [Data.both,job.post.archive,outerSites]
  exact List.mem_filterMap.mpr ⟨z,by rw [both]; exact List.mem_filter.mpr ⟨mz,decide_eq_true off⟩,oz⟩

include a'
open CrossingWire (sideSites Item)
variable {j : Job}

private theorem owner_assigned (m : j ∈ c.plan.jobs) :
    ∃ i ∈ a'.ids, j.Written a'.run.base i ∧
      allocated c.plan.jobs a'.ids j.site = j.site.assign (j.owner i) := by
  obtain ⟨j',mj,i,mi,site,write,eq⟩ := a'.alloc.assignment (z:=j.site) ⟨_,m,rfl⟩
  have same : j' = j := List.inj_on_of_nodup_map a'.prepared.wire.unique mj m
    (congrArg SiteData.addr site)
  subst j'
  exact ⟨_,mi,write,eq⟩

theorem prefixed (_fc : Predict q c a'.ids x tags) (m : j ∈ c.plan.jobs) :
    ∃ i ∈ a'.ids, j.Written a'.run.base i ∧
      DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i)) ∈
        prefixRows c.plan a'.ids q.selected.items (sta q) (revised q) b tags j.site.polarity := by
  obtain ⟨i,mi,wr,eq⟩ := a'.owner_assigned m
  refine ⟨i,mi,wr,?_⟩
  rw [←eq]
  apply List.mem_map_of_mem
  apply List.mem_append_right
  apply List.mem_map_of_mem
  have match_ : c.plan.jobs.map Job.site = q.selected.items.map Item.site :=
    job_sites q.selected.batch.order _
  have member : j.site ∈ q.selected.items.map Item.site := match_ ▸ List.mem_map_of_mem m
  obtain ⟨it,mem,site⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨it,List.mem_filter.mpr ⟨mem,by simp [site]⟩,site⟩


end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
