module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Surface
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedPrice
import Mathlib.Tactic

/-! Charge all departures of the physical queue to the actual published ledger. -/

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


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {c : Block.Records q}
namespace Body
variable (a' : Body q c)




variable {u' : Name} {γ m : ℕ} {w : SpineBack.Window}

include a'

theorem charges (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (rec_ : Cost.Recorded (Repair.words (logWords q)) job.x job.lo job.a.pivot job.hi)
    (fc : Predict q c a'.ids x tags) (logical : BareLogical x J G u')
    (bound : ∀ᶠ τ in levels, ∃ first : First a (middle r) elapsed τ,
      ∃ d : Passage first s y events div initial final work, Second.marked τ d.fresh ⊆ marks τ x ∧
        MergerCharges.TreeBill (archiveReserve d.fresh) x.reserve m (γ * Traversal.available first x) ∧
        (w.dirty false).length + (w.dirty true).length ≤ 99000 * Traversal.available first x) :
    Records.Charges q c a'.join x w 99000 γ m := by
  filter_upwards [a'.departures_le actual edit nil rec_ fc logical,bound] with τ price witness
  obtain ⟨first,d,kept,bill,clipped⟩ := witness
  exact ⟨first,d,kept,bill,(price first).trans (Nat.mul_le_mul_right _ (by decide)),clipped⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
