module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSchedule
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePublishProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchService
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

set_option maxRecDepth 16384
namespace Before
open Block
open DisjointCoreCreate.Relabel (Links)
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Block.Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {z : Lookup (3072+M)}

def Application (γ : ℕ) (look : Bool → Bool → Lookup (3072+M)) : Prop :=
  ∀ {root I J K G u b flip p xs h f src out mid D k}
    {job : Work root I J K G u b flip p xs h f src out}
    {a : Enclosed job mid} {events div y initial final s elapsed work}
    {r : Block.Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work)
    (c : Records q), Surface D k q c → Economy q →
    Predictable q c ∧ ∀ a' : Body q c, ∃ stage : Settlement a' D (look flip b) γ,
      PlannedSweep q stage.x stage.w

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
