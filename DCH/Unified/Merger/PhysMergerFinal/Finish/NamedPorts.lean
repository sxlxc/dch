module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.AddressPorts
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

namespace Boundary
open Extract
variable {pre post : List SiteData}

theorem named (d : Passage first s y events div initial final work)
    (rows : first.pass.ctx.rows = job.rows)
    (pad : TieBookWrapper.Padded I (painted τ I K))
    {c : Columns} (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b)) :
    ∃ pre post : List SiteData, job.l = pre.map SiteData.addr ∧ job.right = post.map SiteData.addr ∧
      (∀ z ∈ pre ++ post, z ∈ job.data.both) ∧
      (west first.pass.ctx.w = true ↔ detects false pre.getLast? job.lo) ∧
      (east first.pass.ctx.w = true ↔ detects true post.head? job.hi) := by
  obtain ⟨pre,post,left,right,fence⟩ := recovery d rows geo same
  obtain ⟨_,cut,_⟩ := fence.cut
  have sub (z) (m : z ∈ pre ++ post) : z ∈ job.data.both := by
    refine on_side job ?_ ?_
    · rw [left,right,←List.map_append]
      exact List.mem_map_of_mem m
    rw [cut]
    rcases List.mem_append.mp m with l|r
    · exact List.mem_append_left _ l
    exact List.mem_append_right _ (List.mem_append_right _ r)
  obtain ⟨_,_,span,_⟩ := job.post.model.span
  have lo := inAll (show job.lo ∈ job.x.lane b by simp [span])
  have hi := inAll (show job.hi ∈ job.x.lane b by simp [span])
  exact ⟨_,_,left,right,sub,fence.left.trans (by_addr first pad lo
    (fun z (m : z ∈ pre.getLast?) => sub z (List.mem_append_left _ (List.mem_of_mem_getLast? m)))
    false).symm,fence.right.trans (by_addr first pad hi
    (fun z (m : z ∈ post.head?) => sub z (List.mem_append_right _ (List.mem_of_mem_head? m)))
    true).symm⟩

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
