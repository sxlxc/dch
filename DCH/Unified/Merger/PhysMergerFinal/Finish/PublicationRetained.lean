module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationDone
import Mathlib.Tactic

/-! Every bypass installed by a job admits a physical owner in the updated archive, with both contact ports discoverable. -/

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
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



include a'
open CrossingWire (sideSites Item)
variable {j : Job}

theorem assigned (m : j ∈ c.plan.jobs) :
    ∃ i ∈ a'.ids, j.Written a'.run.base i ∧
      allocated c.plan.jobs a'.ids j.site = j.site.assign (j.owner i) := by
  obtain ⟨j',mj,i,mi,site,write,eq⟩ := a'.alloc.assignment (z:=j.site) ⟨_,m,rfl⟩
  have same : j' = j := List.inj_on_of_nodup_map a'.prepared.wire.unique mj m
    (congrArg SiteData.addr site)
  subst j'
  exact ⟨_,mi,write,eq⟩

theorem paired (fc : Predict q c a'.ids x tags) (m : j ∈ c.plan.jobs) :
    ∃ i ∈ a'.ids, j.Written a'.run.base i ∧
      DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i)) ∈ x.archive j.site.polarity := by
  obtain ⟨i,mi,wr,eq⟩ := a'.assigned m
  refine ⟨i,mi,wr,?_⟩
  rw [fc.archive,←eq]
  apply List.mem_append_left
  apply List.mem_map_of_mem
  apply List.mem_append_right
  apply List.mem_map_of_mem
  have match_ : c.plan.jobs.map Job.site = ctx.items.map Item.site :=
    job_sites ctx.batch.order _
  have member : j.site ∈ ctx.items.map Item.site := match_ ▸ List.mem_map_of_mem m
  obtain ⟨it,mem,site⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨it,List.mem_filter.mpr ⟨mem,by simp [site]⟩,site⟩

theorem retained (fc : Predict q c a'.ids x tags) (free : x.Unanchored) :
    DisjointCoreBack.Retained c.plan x := by
  constructor
  · intro d
    rw [DisjointCoreFront.nodes,fc.projection.lane,List.map_map]
    rfl
  intro j m
  obtain ⟨i,_,_,mz⟩ := a'.paired fc m
  let owner := DisjointCoreCreate.Incident.owner tags (j.owner i)
  have present := DisjointCoreCreate.Log.both mz
  exact ⟨_,present,rfl,owner,rfl,rfl,
    .inr ⟨free,owner,rfl,.inl rfl⟩,.inr ⟨free,owner,rfl,.inr rfl⟩⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
