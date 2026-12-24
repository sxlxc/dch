module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RememberBoth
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
variable {M : ℕ} {r : Frame (A M)} (q : Routed r y events div initial final s a elapsed work)

def arcs (M : ℕ) := (captureSpace M).trans (spare (extraSpace M))

theorem segment_words : Repair.words (logWords q) = q.output.reg ∘ arcs M := by
  funext i
  have lt : (Fin.natAdd 80 i).val < extraSpace M :=
    (Fin.natAdd 80 i).isLt.trans_le ((Nat.le_add_right _ 4096).trans (Nat.le_add_right ..))
  rw [Repair.words,Function.comp_apply,logWords,dite_eq_left lt]
  rfl

theorem arc_words : q.output.reg ∘ arcs M = (r.reg ∘ shelf _) ∘ arcBank M := by
  funext i
  let N := extraSpace M
  let j := later (3+N) (Fin.natAdd 3 (captureSpace M i))
  have outside (k : Fin 16) : Ends.lane (scratchWidth+(3+N)) k ≠ spareMap (area (3+N)) j := by
    intro e
    have bad := congrArg Fin.val ((spareMap _).injective e)
    change k.val = 16 + (scratchWidth + (3+(captureSpace M i).val)) at bad
    omega
  refine (RegisterMap.outside _ _ _ (kit_away _ j (later_free _ _))).trans ?_
  refine (RegisterMap.outside _ _ _ outside).trans ?_
  exact RegisterMap.outside _ _ _ (fun l => separate_sweep _ l j)

theorem read_both {P : Invariant} {chords : ∀ {x I K}, P.holds x I K → historical.holds x I K}
    (entry : (rememberBoth chords M).saved job (r.reg ∘ shelf _)) :
    CutUndo.Saved job (Repair.cuts (logWords q)) ∧
      Cost.Recorded (Repair.words (logWords q)) job.x job.lo job.a.pivot job.hi := by
  rw [observed,segment_words,arc_words]
  exact entry

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
