module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerSelections
import all DCH.Unified.Merger.TwoPhaseEngine.LevelCharges
import Mathlib.Tactic

/-! Pay the repeated pivot selections from the credit of their original lane. -/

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
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode CertRefine MergerReplace

private theorem from_side {I J : Inputs} {q : Point} {L : List Point} {b d : Bool}
    {old new picks : Finset Point}
    (step : PosState.TicketStep I b q L J) (keep : PreservesSelections I J old new)
    (debit : consumedOrigins I J L old new d picks) :
    credit J new factor + picks.card + (I.report J).length ≤
      credit I old factor + 1 + 81*L.length := by
  obtain ⟨_,edit,rfl,_⟩ := step
  have empty (sd : Bool) : Ledger.Charges I (I.replace b q L) L old new sd ∅ := by
    intro _ h
    simp at h
  cases d
  · simpa only [Finset.card_empty,Nat.add_zero] using Ledger.pay edit keep debit.charges (empty true)
  simpa only [Finset.card_empty,Nat.zero_add] using Ledger.pay edit keep (empty false) debit.charges

theorem consumed {old new : Finset Point} (step : PaintedStep first)
    (subset : chosen first ⊆ new) :
    consumedOrigins (painted τ I K) (painted τ J G) (inputPoints first)
      old new (!b) (spent first old) :=
  Replay.paid (es:=first.reports.flatMap Prod.snd) step rfl (by rw [Bool.not_not]) subset old

theorem pick_payment {old new : Finset Point} (step : PaintedStep first)
    (keep : PreservesSelections (painted τ I K) (painted τ J G) old new)
    (subset : chosen first ⊆ new) (overlap : (chosen first ∩ old).card ≤ 48) :
    credit (painted τ J G) new factor + first.pass.picked +
      ((painted τ I K).report (painted τ J G)).length ≤
      credit (painted τ I K) old factor + 103 + 84*xs.length := by
  have len : (inputPoints first).length = xs.length := by
    simp [inputPoints,DisjointCoreFront.packet]
  have hit := from_side step keep (consumed step subset)
  change credit _ _ _ + _ + _ ≤ _ + 81*(inputPoints first).length at hit
  have count := chosen_bound first overlap
  omega

namespace Passage

theorem local_payment (d : Passage first s y events div initial final work)
    (step : PaintedStep first) :
    credit (painted τ J G) d.newOrigins factor + first.pass.picked +
      ((painted τ I K).report (painted τ J G)).length ≤
      credit (painted τ I K) (priorOrigins first) factor + 103 + 84*xs.length :=
  pick_payment step d.preserve d.recorded ((Finset.card_le_card Finset.inter_subset_right).trans
    (prior_small first))

def account (I : Inputs) (old : Finset Point) (reserve : ℕ) :=
  (1+MergerReplace.oracleCost)*reserve + pointRate*columns I + linearRate*credit I old factor

theorem account_small (I : Inputs) (old : Finset Point) (reserve : ℕ) :
    account I old reserve ≤ (1+MergerReplace.oracleCost)*reserve +
      (pointRate*3 + linearRate*(factor+4)) * (I.left.length+I.right.length) := by
  have col : columns I ≤ (I.left.length + I.right.length) * 3 := by
    have bound := certificatePotential_le I.left.toFinset I.right.toFinset ∅ ∅ 0
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (List.toFinset_card_le _)
      (List.toFinset_card_le _)))
  unfold account
  have le := credit_le I old factor
  rw [Nat.mul_comm] at col le
  rw [Nat.add_assoc,Nat.add_mul (pointRate*3),Nat.mul_assoc pointRate,Nat.mul_assoc linearRate]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ col)
    (Nat.mul_le_mul_left _ le)) _

def costRate := 104 * linearRate

theorem account_bound (d : Passage first s y events div initial final work)
    (now : Current job τ) (step : PaintedStep first) {old new : Finset Point}
    (keep : PreservesSelections (painted τ I K) (painted τ J G) old new)
    (subset : chosen first ⊆ new) (overlap : (chosen first ∩ old).card ≤ 48) :
    frontTime xs + (elapsed + 1 + work) +
      account (painted τ J G) new (archiveReserve (d.result.fresh.map Prod.snd) + untouched job) ≤
      account (painted τ I K) old job.x.reserve +
        costRate * (1 + xs.length) + linearRate*job.m + C_slice*first.pass.tested := by
  have trace := d.linear now step
  have hit := Nat.mul_le_mul_left linearRate (pick_payment step keep subset overlap)
  unfold account costRate
  simp only [TreeBill,Nat.mul_add linearRate,Nat.mul_one,Nat.mul_left_comm linearRate 84,
    Nat.mul_comm linearRate 103,Nat.mul_assoc 104,Nat.mul_add 104] at trace hit ⊢
  omega

theorem local_account (d : Passage first s y events div initial final work)
    (now : Current job τ) (step : PaintedStep first) :
    frontTime xs + (elapsed + 1 + work) +
      account (painted τ J G) d.newOrigins
        (archiveReserve (d.result.fresh.map Prod.snd) + untouched job) ≤
      account (painted τ I K) (priorOrigins first) job.x.reserve +
        costRate * (1 + xs.length) + linearRate*job.m + C_slice*first.pass.tested :=
  d.account_bound now step d.preserve d.recorded ((Finset.card_le_card
    Finset.inter_subset_right).trans (prior_small first))

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
