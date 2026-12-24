module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeRecordWire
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
  (q : Routed r y events div initial final s a elapsed work) (z : Lookup M)


theorem Published.supply {P : Invariant} {D : Directory} {k A' total : ℕ}
    (a : Published P D k A' total q z)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (memo : Remembered h (u p) root (savedHull r)) (search : Bridge.Searches job events div) :
    ∃ t m, (z.program b).Runs q.output t m y.size ∧ WireInput P D k A' (total+m) job (bank t) a.pub.setup.code := by
  obtain ⟨_,go,eq⟩ := program_runs q z a.run
  refine ⟨_,_,go,?_⟩
  rw [eq]
  exact wire_ok q a.values a.info actual edit memo search a.pub a.ok a.right a.saved_eq a.entry a.commit a.accepts

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
