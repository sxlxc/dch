module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeOpenCase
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

set_option maxRecDepth 32768
namespace Before
open Block
open DisjointCoreCreate.Relabel (Links)
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Block.Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {z : Lookup (3072+M)}


open MergerCharges

private def raisePrice {a' : Body q c} (stage : Settlement a' D z 1)
    (pos : 1 ≤ γ) : Settlement a' D z γ :=
  { stage with
    price := by
      filter_upwards [stage.price] with t charge
      obtain ⟨e,d,keep,bill,out,pin⟩ := charge
      refine ⟨e,d,keep,?_,out,pin⟩
      unfold TreeBill at bill ⊢
      exact le_trans bill (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ pos)) }

private def pad {P : Invariant} {A C total : ℕ} (packet_ : Published P D k A total q z)
    (room : A + dispatchFee ≤ C) : Published P D k C (total+dispatchFee) q z :=
  { packet_ with
    entry := by
      have u : 1 ≤ units I J xs := by unfold units;omega
      have n := Nat.mul_le_mul_left dispatchFee u
      have cap := Nat.mul_le_mul_right (units I J xs) room
      rw [Nat.add_mul] at cap
      have cost := packet_.entry
      omega }

private theorem spare (n m extra : ℕ) : ceiling n + m ≤ ceiling (n + m + extra + addSpace) := by
  unfold ceiling secondSpace; omega


private theorem paid {P : Invariant} {m n m' : ℕ}
    (packet_ : Published P D k m (elapsed+1+(work+1+(q.time+1))) q z)
    (eq : packet_.pub.setup.code = Repair.triple flip)
    (space : m + dispatchFee ≤ m')
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (memo : Remembered h (u p) root (savedHull r)) (search : Bridge.Searches job events div)
    (room : y.size ≤ n) :
    ∃ t j, (z.program b).Runs q.output t j n ∧
      WireInput P D k m' (elapsed+1+(work+1+(q.time+1+(dispatchFee+j))))
        job (bank t) (Repair.triple flip) := by
  obtain ⟨t,m,go,wire⟩ := (pad packet_ space).supply q z actual edit memo search
  change WireInput _ _ _ _ _ _ _ packet_.pub.setup.code at wire
  rw [eq,show elapsed+1+(work+1+(q.time+1))+dispatchFee+m =
    elapsed+1+(work+1+(q.time+1+(dispatchFee+m))) by omega] at wire
  exact ⟨t,m,go.mono le_rfl room,wire⟩

theorem closed_runs {extra : ℕ} (pos : 1 ≤ γ) (input : Surface D k q c)
    (memo : Remembered h (u p) root (savedHull r))
    (opt : Economy q) (flags : FaceFlags q false false) :
    ∃ t m, ((onHand M b).program b).Runs q.output t m (openPeak q) ∧
      WireInput (caseInvariant γ) D ((caseInvariant γ).pricing.balance I K job.x)
        (ceiling (caseSize M extra)) (elapsed+1+(work+1+(q.time+1+(dispatchFee+m))))
        job (bank t) (Repair.triple flip) := by
  obtain ⟨us,vs,cut⟩ := job.post.contiguous
  obtain ⟨pred,make⟩ := input.closed_planned cut opt (flags.closed input.edit)
  obtain ⟨a'⟩ := Surface.body q input pred
  obtain ⟨stage,plan⟩ := make a'
  obtain ⟨packet_,eq⟩ := (raisePrice stage pos).ready plan input
    (fixed_le (fun _ b => onHand M b) flip b)
  have room : y.size ≤ openPeak q := by rw [openPeak,q.size];exact Nat.le_add_right ..
  exact paid packet_ eq (spare _ _ _) input.built input.edit memo input.search room

end Before
end DCH.Unified.Merger.PhysMergerFinal.Finish
