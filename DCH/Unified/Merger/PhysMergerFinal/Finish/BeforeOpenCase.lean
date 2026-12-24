module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeApplicationProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCapacity
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenChoose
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

abbrev caseInvariant (γ : ℕ) := Block.indexed 99000 (γ + Before.price * 99100)
abbrev CaseRoutine (M : ℕ) := Bool → Bool → Bool → Bool → Routine (W (3072+M)) 10

def caseSize (M : ℕ) (extra : ℕ := 0) :=
  allowance (fun _ b => onHand M b) + dispatchFee + extra + addSpace

/-- Publication interface for one or two moving faces.
Both boundary tests have returned and the register frame is restored. -/
def OpenCase (M γ : ℕ) (code : CaseRoutine M) (extra : ℕ := 0) : Prop :=
  ∀ {root I J K G u b flip p xs h f src out mid D k}
    {job : Work root I J K G u b flip p xs h f src out}
    {a : Enclosed job mid} {events div y initial final s elapsed work}
    {r : Block.Frame (A (3072+M))} {left right : Bool}
    (q : Routed r y events div initial final s a elapsed work),
    PerturbedEdit I K b p xs J G flip →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (src.reg (Start.reg 1)) flip xs →
    Remembered h (u p) root (savedHull r) →
    (SavedPins.observe (current_chords 99000 (γ + Before.price * 99100)) M).saved job
      (r.reg ∘ shelf _) → Built job →
    ((caseInvariant γ).holds job.x I K ∧ AtView D root I K u k h job.x p) →
    Bridge.Searches job events div → Economy q →
    y.size ≤ ceiling 0 * (volume I + xs.length) + f.keys.card →
    Moving q left right →
    ∃ t m, (code flip b left right).Runs q.output t m (openPeak q) ∧
      WireInput (caseInvariant γ) D ((caseInvariant γ).pricing.balance I K job.x)
        (ceiling (caseSize M extra)) (elapsed+1+(work+1+(q.time+1+(dispatchFee+m))))
        job (bank t) (Repair.triple flip)

end Before
end DCH.Unified.Merger.PhysMergerFinal.Finish
