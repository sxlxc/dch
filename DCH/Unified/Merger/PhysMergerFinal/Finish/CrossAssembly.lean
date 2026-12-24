module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossOld
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossFresh
import Mathlib.Tactic

/-! All owner records of the concrete archive have sound descriptors prior to building the incident index. -/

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


theorem classification (alloc : Alloc q c k ids)
    (m : z ∈ (result q c ids g pre post rim).archive d) (own : z.owner ≠ none) :
    (∃ i ∈ c.plan.jobs, ∃ t, z = Incident.site (relabel q) (i.site.assign (i.owner t))) ∨
    ∃ u ∈ job.data.archive d, ∃ o, u.owner = some o ∧ z = Incident.site (relabel q) u := by
  change z ∈ archiveRows q c ids d at m
  rcases List.mem_append.mp m with m|m
  · left
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp my with plain|hit
    · exact (own (by simp [Incident.site,fresh_freeAt q ctx d y plain])).elim
    obtain ⟨j,mj,i,rfl⟩ := placed_owner q c ids alloc hit
    exact ⟨_,mj,i,rfl⟩
  right
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  cases e : y.owner with
  | none => exact (own (by simp [Incident.site,e])).elim
  | some o => exact ⟨_,(ctx.bg.keep d).subset my,o,e,rfl⟩

theorem crossing (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (m : z ∈ (result q c ids g pre post rim).archive d) (own : z.owner ≠ none) :
    Crossing (result q c ids g pre post rim) z := by
  have map : (result q c ids g pre post rim).all = job.data.all.map (loc (relabel q)) := by
    unfold Data.all;rw [List.map_append];rfl
  rcases classification q c ids g pre post rim alloc m own with
    ⟨j,mj,i,rfl⟩ | ⟨u,mu,o,e,rfl⟩
  · exact (new_crossing q c mj i).refresh map
  exact (old_crossing old mu e).refresh map

theorem crossings (alloc : Alloc q c k ids) (old : Boundaries job.x) :
    Crossings (result q c ids g pre post rim) :=
  fun _ _ m own => ⟨(crossing q c ids g pre post rim alloc old m own).refs,
    fun _ h => (crossing q c ids g pre post rim alloc old m own).clean h⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
