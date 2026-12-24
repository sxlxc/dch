module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedBudget
public import DCH.Unified.Merger.MergerCharges.Drops
import all DCH.Unified.Merger.PhysMergerFinal.Finish.Redemption
import Mathlib.Tactic

/-! Additional border scans may consume the same origins as a bridge
search or the mixed sweep. The union of all phase decreases is a common
upper bound. The rate is multiplied by a constant for repeated scans. -/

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

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

open MergerReplace

open CertRefine (credit credit_le)

namespace Traversal

variable {x : Data} {ρ fee : ℕ}


def losses (first : First a target elapsed τ) (x : Data) :=
  let old := marks τ job.x
  let new := marks τ x
  let side := drops (painted τ I K) (painted τ J G) (inputPoints first) old new
  side false ∪ side true

def available (first : First a target elapsed τ) (x : Data) :=
  allowance first + (losses first x).card

theorem loss_subset {z} {A : Finset Point} (used :
    consumedOrigins (painted τ I K) (painted τ J G) (inputPoints first)
      (marks τ job.x) (marks τ x) z A) :
    A ⊆ losses first x := by
  intro v mv
  have fall := mem_drops.mpr (used.charges _ mv)
  cases z
  · exact Finset.mem_union_left _ fall
  exact Finset.mem_union_right _ fall

theorem used_le {z} {A : Finset Point} (used :
    consumedOrigins (painted τ I K) (painted τ J G) (inputPoints first)
      (marks τ job.x) (marks τ x) z A) :
    1 + A.card + xs.length ≤ available first x := by
  have le := Finset.card_le_card (loss_subset (first:=first) (x:=x) used)
  unfold available allowance units
  omega

theorem preserved (d : Passage first s y events div initial final work)
    (saved : Second.marked τ d.fresh ⊆ marks τ x) :
    PreservesSelections (painted τ I K) (painted τ J G) (marks τ job.x) (marks τ x) :=
  fun i v m n hit inside => saved (d.keep i v m n hit inside)

private theorem charge {I J : Inputs} {b : Bool} {p : Point} {xs : List Point}
    {old new : Finset Point} (step : PosState.TicketStep I b p xs J)
    (keep : PreservesSelections I J old new) :
    credit J new factor +
      (drops I J xs old new false ∪ drops I J xs old new true).card ≤
      credit I old factor + 1 + 81*xs.length := by
  obtain ⟨_,edit,rfl,_⟩ := step
  obtain ⟨A,B,l,r,_,e⟩ := disjoint_charges (I:=I) (K:=I.replace b p xs)
    (L:=xs) (old:=old) (new:=new)
  rw [←e]
  exact (Nat.le_add_right _ _).trans (Ledger.pay edit keep l r)

theorem debit (d : Passage first s y events div initial final work)
    (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (saved : Second.marked τ d.fresh ⊆ marks τ x) :
    extra (painted τ J G) (marks τ x) + first.pass.picked + damage job τ ≤
        extra (painted τ I K) (marks τ job.x) + 103 + 87*xs.length ∧
    extra (painted τ J G) (marks τ x) + (losses first x).card ≤
        extra (painted τ I K) (marks τ job.x) + 1 + 84*xs.length := by
  have keep := preserved d saved
  have bound := (Finset.card_le_card (Selection.overlap first step geo)).trans (prior_small first)
  have pay := pick_payment step keep (d.selected.trans saved) bound
  have damages := damage_bound first
  rw [end_columns,start_columns step] at damages
  have charged : credit (painted τ J G) (marks τ x) factor + (losses first x).card ≤
      credit (painted τ I K) (marks τ job.x) factor + 1 + 81*(inputPoints first).length :=
    charge step keep
  have len : (inputPoints first).length = xs.length := by
    simp [inputPoints,DisjointCoreFront.packet]
  rw [len] at charged
  unfold extra
  constructor <;> omega

theorem windowBound (d : Passage first s y events div initial final work)
    (edit : PerturbedEdit I K b p xs J G flip) (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (saved : Second.marked τ d.fresh ⊆ marks τ x)
    (pad : TieBookWrapper.Padded I (painted τ I K)) :
    available first x ≤ 512*(volume I + xs.length) := by
  have drop := (debit d step geo saved).1
  have bound := extra_small (painted τ I K) (marks τ job.x)
  have size := remaining edit
  have support : (losses first x).card ≤ (painted τ I K).left.length +
      (painted τ I K).right.length := by
    apply (Finset.card_union_le ..).trans
    exact Nat.add_le_add ((Finset.card_filter_le ..).trans (List.toFinset_card_le _))
      ((Finset.card_filter_le ..).trans (List.toFinset_card_le _))
  rw [pad.left,pad.right] at bound support
  unfold available allowance units
  unfold TieBookWrapper.volume at *
  unfold factor at bound
  omega

end Traversal

end DCH.Unified.Merger.PhysMergerFinal.Finish
