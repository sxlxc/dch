module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLiveCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexInstalled
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCombined
import Mathlib.Tactic

/-! Absolute address accounting of the fresh sites and surviving cut rows before graph projection. -/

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



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open DisjointCoreCreate
open CrossingWire

variable {lost : List ℕ}

abbrev issued (q : Block.Routed r y events div initial final s a elapsed work)
    {ctx : Context q} (c : Block.Records q ctx) (a' : Body q c) :=
  extraIds (sta q) ctx.rows a'.ids ctx.items

theorem Replayed.inventory (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (_search : Bridge.Searches job events div)
    (loss : ((x.cuts false ++ x.cuts true).flatMap Cut.ids ++ lost).Perm
      ((surviving job false ++ surviving job true).flatMap Cut.ids)) :
    (x.liveIds c.plan.hull.root (a'.installedTable tags) ++ lost).Nodup ∧
    (x.liveIds c.plan.hull.root (a'.installedTable tags)).toFinset =
      (ctx.bg.ext.keys ∪ (issued q c a').toFinset) \ lost.toFinset := by
  have start := a'.image
  have fresh := fresh_ids ctx.batch start a'.alloc
  have jobs : c.plan.jobs.map Job.site = ctx.items.map Item.site :=
    job_sites ctx.batch.order _
  have pr := replay.data.projection
  have full := archive_perm a'.alloc jobs replay.data.archive
  have same : ∀ v ∈ job.data.all, (a'.installedTable tags (Relabel.loc tags v)).addr =
      (a'.tab v).addr := by
    intro v mv
    change (Indexing.mapped job (Relabel.loc tags) a'.tab (Relabel.loc tags v)).addr = _
    rw [pr.mapped_eq _ mv]
  have result := pr.live actual edit a'.loc (fun _ _ => rfl) same loss a'.total fresh
    (siteLoss:=[]) (by simpa using! full)
  have eq : c.plan.hull.root = root := c.read.rootAt
  simpa only [eq,List.append_nil] using! result

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
