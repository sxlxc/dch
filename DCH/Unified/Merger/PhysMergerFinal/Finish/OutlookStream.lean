module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookOrder
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ContextPredict
import Mathlib.Tactic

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
open DisjointCoreCreate Relabel
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)

def relabel := Excursion.tags q.selected.ls q.selected.rs

def freshAt (ctx : Context q) (d : Bool) := plainSide b d (sta q) ctx.rows

def fresh (d : Bool) := plainSide b d (sta q) (revised q)

def archiveRows (d : Bool) :=
  Indexing.prefixRows c.plan ids ctx.items (sta q) ctx.rows b (relabel q) d ++
    Indexing.refresh (relabel q) (ctx.bg.stock d)

def streamAt (ctx : Context q) (d : Bool) := Indexing.refresh (relabel q) (pre d ++ (freshAt q ctx d ++ post d))

def stream (d : Bool) := Indexing.refresh (relabel q) (pre d ++ (fresh q d ++ post d))

def result := Outlook.view job q.selected.ls q.selected.rs g (archiveRows q c ids) rim
  (some (Outlook.file (archiveRows q c ids) (streamAt q pre post ctx)))

theorem fresh_freeAt (ctx : Context q) (d : Bool) : ∀ z ∈ freshAt q ctx d, z.owner = none := by
  intro z mz
  apply ctx.free
  unfold freshAt plainSide at mz
  split at mz
  · exact List.mem_append_right _ mz
  exact List.mem_append_left _ mz

theorem fresh_free (d : Bool) : ∀ z ∈ fresh q d, z.owner = none :=
  fresh_freeAt q (.original q) d

theorem owned {k : Heap} (alloc : Alloc q c k ids) (d : Bool) :
    ∀ z ∈ (CrossingWire.sideSites ctx.items d).map (Indexing.allocated c.plan.jobs ids),
      z.owner ≠ none := by
  intro z mz
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
  obtain ⟨it,mit,rfl⟩ := List.mem_map.mp mv
  have hit := Indexing.in_jobs ctx.batch.order c.plan.frame (List.mem_filter.mp mit).1
  obtain ⟨j,_,i,_,_,_,eq⟩ := alloc.assignment hit
  rw [eq]
  exact nofun

theorem plainAt {k : Heap} (alloc : Alloc q c k ids) (d : Bool)
    (outside : (pre d ++ post d).Perm (Archive.ordinary (ctx.bg.stock d))) :
    History.plain (result q c ids g pre post rim) d = streamAt q pre post ctx d :=
  Outlook.ordinary (Outlook.insert_rows (fresh_freeAt q ctx d) (owned q c ids alloc d) outside)

theorem plain (c : Records q) (ids : List ℕ) (g : Heap)
    (pre post : Bool → List SiteData) (rim : List Loc) {k : Heap} (alloc : Alloc q c k ids) (d : Bool)
    (outside : (pre d ++ post d).Perm (Archive.ordinary (job.data.archive d))) :
    History.plain (result q c ids g pre post rim) d = stream q pre post d :=
  plainAt q c ids g pre post rim alloc d outside

theorem retained_cuts (d : Bool) (u) (m : u ∈ Retiring.surviving job d) :
    ∃ k ∈ (result q c ids g pre post rim).cuts d, u.addr = k.addr := by
  have eq := congrArg (List.map Prod.fst) (job.post.model.retained d)
  rw [List.map_map,List.map_map] at eq
  change (job.data.cuts d).map Cut.addr = (Retiring.surviving job d).map Cut.addr at eq
  have mem : u.addr ∈ (job.data.cuts d).map Cut.addr := by rw [eq];exact List.mem_map_of_mem m
  obtain ⟨v,mv,addr⟩ := List.mem_map.mp mem
  exact ⟨Outlook.refreshed g (Relabel.cut (relabel q) v),List.mem_map_of_mem mv,addr.symm⟩

theorem proj (old : SpineFront.HistoricalTips job.x I K b) :
    Indexing.Projection job (q.selected.ls 5) (q.selected.rs 5) (result q c ids g pre post rim)
      (loc (relabel q)) :=
  Outlook.projection old q.selected.choice.lo q.selected.choice.hi

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
