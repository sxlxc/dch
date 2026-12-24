module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Supplied
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeWire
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

namespace Before
open Block
open BackPrep (Source storeReg)
open RegisterMap (gather store)
open WireToBack (WireToBackWidth)
variable {M : ℕ} {r : Block.Frame (A M)}

structure Published (P : Invariant) (D : Directory) (k A' total : ℕ)
    (q : Routed r y events div initial final s a elapsed work) (z : Lookup M) where
  info : Records q
  front : ℕ
  phase : ℕ
  names : Name
  window : SpineBack.Window
  pub : Publication P D k front phase job names info.plan window
  commit : Repair.PreparedCommit pub.run.log pub.run.book flip info.win.pre (regs q) pub.run.t.heap pub.committed
  accepts : pub.setup.accepts (regs q ∘ Repair.serviceSlot)
  values : Fin M → Word
  cost : ℕ
  run : z.call.Runs (z.start q) ⟨values,q.output.heap⟩ cost y.size
  ok : Provided q values info z.inputs window
  right : window.right = job.right
  saved_eq : pub.recorded = Finish.saved job
  entry : total+(z.fixed b+cost) ≤ front + phase + A'*units I J xs

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
