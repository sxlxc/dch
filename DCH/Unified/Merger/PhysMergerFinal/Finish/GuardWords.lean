module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardCapture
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
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
open CutUndo (tap)
variable {M : ℕ}

open GuardRegister
variable {r : Frame (A M)} (q : Routed r y events div initial final s a elapsed work)

def walked (M : ℕ) (east : Bool) : BackPrep.Source (Space M) :=
  .copy (undoIx M (Fin.castAdd 32 (cells (if east then 2 else 1))))

theorem read_guard {P : Invariant} {chords : ∀ {x I K}, P.holds x I K → historical.holds x I K}
    (entry : (rememberGuard chords M).saved job (r.reg ∘ shelf _)) (v : Fin M → Word) :
    CutUndo.Saved job (Repair.cuts (logWords q)) ∧
      Cost.Recorded (Repair.words (logWords q)) job.x job.lo job.a.pivot job.hi ∧
      (walked M false).value (signals q v) = .ptr a.left.addr ∧
      (walked M true).value (signals q v) = .ptr a.right.addr := by
  obtain ⟨cuts,arcs⟩ := read_both q (chords:=chords) entry.1
  refine ⟨cuts,arcs,?_⟩
  have west : West job (Repair.cuts (logWords q)) := by
    rw [observed]
    exact entry.2
  simp only [walked,BackPrep.Source.value,undo_eq]
  exact west a

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
