module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPrior
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginCarry
import Mathlib.Tactic

/-! Project the physically assigned owner identifiers onto the refreshed archives. -/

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



open DisjointCoreCreate
open Indexing.OwnerPorts
abbrev patches := (c.plan.jobs.zip a'.ids).map fun p => p.1.owner p.2

private theorem set_owner {j : Job} {i : ℕ} (m : j ∈ c.plan.jobs)
    (wr : j.Written a'.run.base i) :
    allocated c.plan.jobs a'.ids j.site = j.site.assign (j.owner i) := by
  obtain ⟨j',mj,i',_,site,wr',eq⟩ := a'.alloc.assignment ⟨_,m,rfl⟩
  have same := List.inj_on_of_nodup_map a'.prepared.wire.unique mj m
    (show j'.site.addr = j.site.addr from congrArg SiteData.addr site)
  subst j'
  have head : Word.ptr i' = Word.ptr i := congrFun (Option.some.inj (wr'.2.symm.trans wr.2)) 5
  obtain rfl := Word.ptr.inj head
  exact eq

private theorem owner_list {o : OwnerRec} :
    o ∈ a'.patches ↔ ∃ s ∈ c.plan.jobs.map Job.site,
      (allocated c.plan.jobs a'.ids s).owner = some o := by
  constructor
  · intro m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨mj,_,wr⟩ := (zipped a'.alloc.writes).2 _ mp
    exact ⟨p.1.site,List.mem_map_of_mem mj,by rw [a'.set_owner mj wr];rfl⟩
  rintro ⟨s,ms,own⟩
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp ms
  obtain ⟨p,mp,rfl⟩ := (zipped a'.alloc.writes).1 _ mj
  rw [a'.set_owner mj ((zipped a'.alloc.writes).2 _ mp).2.2] at own
  obtain rfl := Option.some.inj own
  exact List.mem_map_of_mem mp

theorem patches_sub (_edit : PerturbedEdit I K b p xs J G flip)
    (_search : Bridge.Searches job events div) (fc : Predict q c a'.ids x tags)
    (o : OwnerRec) : o ∈ owners x ↔
      ∃ p ∈ owners job.data ++ a'.patches, Incident.owner tags p = o := by
  have keeps : owners job.data = (stockRows ctx.bg).filterMap SiteData.owner := by
    simp only [owners,Data.both,stockRows,List.filterMap_append,ctx.owners]
  rw [keeps]
  have image := a'.image
  let ps := ctx.items
  have eq : c.plan.jobs.map Job.site = ps.map CrossingWire.Item.site :=
    job_sites ctx.batch.order _
  let side (d) := plainSide b d (sta q) ctx.rows
  have plain {z : SiteData} {d} (m : z ∈ side d) : z.owner = none := by
    apply (image.site _ ?_).2
    cases b <;> cases d <;> simp [side,plainSide] at m <;> simp [m]
  let raw := fun d => assignedSide c.plan.jobs a'.ids ps (sta q) ctx.rows b d
  have split_ (s : SiteData) : s ∈ x.both ↔ ∃ z ∈ (Indexing.stockRows ctx.bg) ++ (raw false ++ raw true),
      Incident.site tags z = s := by
    rw [←List.mem_map,Data.both,fc.archive,fc.archive]
    simp only [prefixRows,refresh,List.map_append,stockRows,List.mem_append,raw,ps]
    tauto
  have patches' (y : OwnerRec) : y ∈ a'.patches ↔
      ∃ z ∈ raw false ++ raw true, z.owner = some y := by
    rw [a'.owner_list,eq]
    have perm := side_perm ps
    constructor
    · rintro ⟨s,ms,own⟩
      refine ⟨_,?_,own⟩
      have mem := perm.mem_iff.mpr ms
      rcases List.mem_append.mp mem with n|n
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem n))
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem n))
    rintro ⟨z,m,own⟩
    have exists_ (d) (at_ : z ∈ raw d) :
        ∃ s ∈ ps.map CrossingWire.Item.site, (allocated c.plan.jobs a'.ids s).owner = some y := by
      rcases List.mem_append.mp at_ with l|r
      · rw [plain (d:=d) l] at own;contradiction
      obtain ⟨s,m,rfl⟩ := List.mem_map.mp r
      refine ⟨s,perm.mem_iff.mp ?_,own⟩
      cases d
      · exact List.mem_append_left _ m
      exact List.mem_append_right _ m
    exact (List.mem_append.mp m).elim (exists_ false) (exists_ true)
  constructor
  · intro m
    obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp m
    obtain ⟨z,mz,rfl⟩ := (split_ s).mp ms
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp own
    refine ⟨y,?_,rfl⟩
    rcases List.mem_append.mp mz with m|m
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,m,hy⟩)
    exact List.mem_append_right _ ((patches' y).mpr ⟨_,m,hy⟩)
  rintro ⟨p,mp,rfl⟩
  apply List.mem_filterMap.mpr
  obtain ⟨z,mz,hy⟩ : ∃ z ∈ (Indexing.stockRows ctx.bg) ++ (raw false ++ raw true), z.owner = some p := by
    rcases List.mem_append.mp mp with m|m
    · obtain ⟨s,n,e⟩ := List.mem_filterMap.mp m
      exact ⟨_,List.mem_append_left _ n,e⟩
    obtain ⟨s,n,e⟩ := (patches' p).mp m
    exact ⟨_,List.mem_append_right _ n,e⟩
  exact ⟨_,(split_ _).mpr ⟨z,mz,rfl⟩,Option.map_eq_some_iff.mpr ⟨_,hy,rfl⟩⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
