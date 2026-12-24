module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookInventory
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookStream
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


theorem archive_eq (d : Bool) :
    (result q c ids g pre post rim).archive d =
      Indexing.prefixRows c.plan ids ctx.items (sta q) ctx.rows b (relabel q) d ++
        Indexing.refresh (relabel q) (ctx.bg.stock d) := rfl

theorem unique (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (image : Indexing.PlainImage ctx.archive (sta q) ctx.rows)
    {k : Heap} (alloc : Alloc q c k ids) :
    (Data.ids (result q c ids g pre post rim) root).Nodup := by
  obtain ⟨tab,locate⟩ := Outlook.location job
  have fresh_ := Indexing.fresh_ids ctx.batch image alloc
  have jobs : c.plan.jobs.map Job.site = ctx.items.map CrossingWire.Item.site :=
    Indexing.job_sites ctx.batch.order _
  have sites := Indexing.archive_perm alloc jobs (archive_eq q c ids g pre post rim)
  apply (proj q c ids g pre post rim old).body actual edit locate (fun _ _ => rfl) _ fresh_ sites.subperm
  rw [List.flatMap_append,List.flatMap_append]
  exact ((Outlook.cut_ids g job q.selected.ls q.selected.rs false).append
    (Outlook.cut_ids g job q.selected.ls q.selected.rs true)).subperm

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
