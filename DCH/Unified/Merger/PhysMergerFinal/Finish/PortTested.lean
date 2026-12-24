module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortFields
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
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


def Tested (east response : Bool) :=
  ∃ t, (Boundary.test east).Runs (flagInput q east) t 12 q.output.size ∧
    t.heap = q.output.heap ∧ t.reg 7 = TieBookWrapper.bit response

theorem Routed.tests (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (d : Passage first s y events div initial final work) (rows : first.pass.ctx.rows = job.rows)
    (pad : TieBookWrapper.Padded I (painted τ I K))
    {c : Columns} (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b)) :
    Tested q false (Boundary.west first.pass.ctx.w) ∧
      Tested q true (Boundary.east first.pass.ctx.w) := by
  obtain ⟨pre,post,l,r,sub,west,east⟩ := Boundary.named d rows pad geo same
  have site : (flagInput q false).reg 0 = optPtr (pre.getLast?.map SiteData.addr) := by
    simp [q.flag_site,l]
  have site' : (flagInput q true).reg 0 = optPtr (post.head?.map SiteData.addr) := by
    simp [q.flag_site,r,front]
  have lo : (flagInput q false).reg 1 = .ptr job.lo.addr := q.flag_pivot false
  have hi : (flagInput q true).reg 1 = .ptr job.hi.addr := q.flag_pivot true
  exact ⟨Boundary.test_runs site rfl lo (fun z m => q.outer_read actual edit
      (sub z (List.mem_append_left _ (List.mem_of_mem_getLast? m))) false) west,
    Boundary.test_runs site' rfl hi (fun z m => q.outer_read actual edit
      (sub z (List.mem_append_right _ (List.mem_of_mem_head? m))) true) east⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
