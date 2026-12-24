module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchGraph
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

namespace OwnerPatch
structure Origin (job : Work root I J K G u b flip p xs h f src out) (x : Data)
    (v : Saved) (dest : Map) : Prop where
  old : ∀ p, enabled v p → ∀ o ∈ owners x, o.addr = dest p →
    ∃ z, Ticket.Incident job p.1 z ∧ Ticket.Caption job v p.2 z ∧
      z.leftSrc.addr = o.leftSrc.addr ∧ z.rightSrc.addr = o.rightSrc.addr
  hit : ∀ d z, Ticket.Incident job d z → ∀ o ∈ owners x, z.leftSrc.addr = o.leftSrc.addr →
    z.rightSrc.addr = o.rightSrc.addr → ∃ p, enabled v p ∧ dest p = o.addr
end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
