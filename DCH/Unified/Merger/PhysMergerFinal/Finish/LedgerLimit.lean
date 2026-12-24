module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerArchive
import Mathlib.Tactic

/-! A natural-valued reserve shared by every sufficiently small perturbation. -/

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

namespace Passage
variable {x : Data}

def deposits (I : Inputs) (K : Finset Point) (x : Data) : Set ℕ :=
  {n | ∀ᶠ τ in levels, n ≤ capital I K x τ}

def balance (I : Inputs) (K : Finset Point) (x : Data) :=
  sSup (deposits I K x)

def depositRate := (pointRate*3 + linearRate*(factor+4))*8

theorem cap (ok : I.Legal) (K : Finset Point) (x : Data) :
    ∀ᶠ τ in levels, capital I K x τ ≤
      (1+oracleCost)*x.reserve + depositRate * volume I := by
  filter_upwards [TieBookWrapper.padded ok K] with τ pad
  apply (account_small _ _ _).trans
  unfold depositRate
  rw [Nat.mul_assoc _ 8]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [pad.left,pad.right]
  unfold TieBookWrapper.volume
  omega

theorem deposit_le (ok : I.Legal) (K : Finset Point) (x : Data) :
    (1+oracleCost)*x.reserve + depositRate * volume I ∈ upperBounds (deposits I K x) := by
  intro n m
  change ∀ᶠ τ in levels, n ≤ capital I K x τ at m
  obtain ⟨_,one,two⟩ := (Eventually.and m (cap ok K x)).exists
  exact one.trans two

theorem occupied (I : Inputs) (K : Finset Point) (x : Data) :
    (deposits I K x).Nonempty :=
  ⟨0,show ∀ᶠ τ in levels, 0 ≤ capital I K x τ from Eventually.of_forall fun _ => Nat.zero_le _⟩

theorem creationBound (ok : I.Legal) (K : Finset Point) (x : Data) :
    balance I K x ≤ charge I x + depositRate * volume I := by
  apply (csSup_le (occupied I K x) (deposit_le ok K x)).trans
  exact Nat.add_le_add_right ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) _

theorem settled (ok : I.Legal) (K : Finset Point) (x : Data) :
    ∀ᶠ τ in levels, balance I K x ≤ capital I K x τ :=
  Nat.sSup_mem (occupied I K x) ⟨_,deposit_le ok K x⟩

theorem near (ok : I.Legal) (K : Finset Point) (x : Data) :
    ∃ᶠ τ in levels, capital I K x τ ≤ balance I K x := by
  intro larger
  exact Nat.not_succ_le_self _ (le_csSup (s:=deposits I K x) ⟨_,deposit_le ok K x⟩
    (show balance I K x + 1 ∈ deposits I K x from larger.mono fun _ h => Nat.lt_of_not_ge h))

def Posted (d : Passage first s y events div initial final work) (x : Data) : Prop :=
  (d.fresh.map (Selection.costView τ)).Perm
    ((x.both.filter fun z => z.owner.isNone).map (Selection.costView τ))

theorem settled_step (edit : PerturbedEdit I K b p xs J G flip)
    {g : Heap} {u' : Name} (graph : Graph x root g) (logical : Logical x J G u') :
    ∃ᶠ τ in levels, ∀ first : First a target elapsed τ,
      ∀ d : Passage first s y events div initial final work, d.Posted x →
      frontTime xs + (elapsed + 1 + work) + balance J G x ≤
        balance I K job.x + costRate * (1 + xs.length) +
          linearRate*job.m + C_slice*first.pass.tested := by
  have old := near edit.pivot.2.2.1 K job.x
  have all := (current job logical.legal).and
    (edit.geometry.and (job.post.links.and (logical.cert.and (settled logical.legal G x))))
  apply (old.and_eventually all).mono
  rintro τ ⟨less,now,⟨step,_⟩,⟨_,geo,_⟩,cert,new⟩ first d paid
  have h := d.posted now step geo graph cert paid
  exact (Nat.add_le_add_left new _).trans (h.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right less _) _) _))

theorem settle (edit : PerturbedEdit I K b p xs J G flip)
    {g : Heap} {u' : Name} (graph : Graph x root g) (logical : Logical x J G u')
    {fee : ℕ} (output : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      ∃ d : Passage first s y events div initial final work, d.Posted x ∧
        linearRate*job.m + C_slice*first.pass.tested ≤ fee) :
    frontTime xs + (elapsed + 1 + work) + balance J G x ≤
      balance I K job.x + costRate * (1 + xs.length) + fee := by
  obtain ⟨_,read,first,d,post,le⟩ :=
    ((settled_step edit graph logical).and_eventually output).exists
  have := read first d post
  omega

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
