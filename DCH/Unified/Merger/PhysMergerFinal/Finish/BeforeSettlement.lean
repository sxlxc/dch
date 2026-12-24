module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeEvidence
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceProgram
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
namespace Block
open DisjointCoreCreate.Relabel (Links)
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {z : Lookup (3072+M)}

theorem Settlement.ready {a' : Body q c} {C : ℕ}
    (stage : Settlement a' D z γ)
    (plan : PlannedSweep q stage.x stage.w)
    (src : Surface D k q c) (bound : z.fixed b ≤ C) :
    ∃ packet_ : Before.Published (indexed 99000 (γ + Before.price * 99100)) D ((indexed 99000 (γ + Before.price * 99100)).pricing.balance I K job.x)
      C (elapsed+1+(work+1+(q.time+1))) q z, packet_.pub.setup.code = Repair.triple flip := by
  have units_ : 1 ≤ units I J xs := by unfold units;omega
  have fits := bound.trans ((Nat.mul_one C).symm.le.trans (Nat.mul_le_mul_left C units_))
  exact stage.proof.reserve src.built src.edit src.free src.nil (src.old b) src.search src.graph
    src.packet stage.predict stage.geometry plan stage.clean stage.start stage.local_
    (Outlook.perm_plain stage.x) stage.jump stage.left stage.right stage.west stage.east
    stage.run stage.provided (by decide) stage.price (by omega)


end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
