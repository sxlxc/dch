module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBudget
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardConsistent
import Mathlib.Tactic

/-! Choose a least-reserve interpretation independently of the perturbation. -/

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


open MergerCharges MergerReplace
open Traversal (available)
namespace EnclosedSpan

namespace OpenBudget
variable {x : Data} {old price rows time q v w m n : ℕ} {ys zs : List SiteData}


theorem marks_equal (τ : Params) (same : List.Forall₂ GuardLift.Same ys zs) :
    Second.marked τ ys = Second.marked τ zs := by
  induction same with
  | nil => rfl
  | @cons z z' ys zs one tail ih =>
    rw [show z :: ys = [z] ++ ys from rfl,show z' :: zs = [z'] ++ zs from rfl,
      Selection.appended,Selection.appended,ih]
    congr 1
    ext p
    simp only [Selection.marked_iff,List.mem_singleton,exists_eq_left,one.lo,one.hi]

theorem transfer {prior L R L' R' : List SiteData}
    (kept : Second.marked τ prior ⊆ Second.marked τ (L' ++ R'))
    (b : ∀ x, OpenBudget first x (archiveReserve prior) (L' ++ R') time price rows)
    (left : List.Forall₂ GuardLift.Same L' L) (right : List.Forall₂ GuardLift.Same R' R)
    (cheap : archiveReserve (L ++ R) ≤ archiveReserve (L' ++ R')) :
    Second.marked τ prior ⊆ Second.marked τ (L ++ R) ∧
    ∀ x, OpenBudget first x (archiveReserve prior) (L ++ R) time price rows := by
  have eq : Second.marked τ (L' ++ R') = Second.marked τ (L ++ R) := by
    rw [Selection.appended,Selection.appended,marks_equal τ left,marks_equal τ right]
  refine ⟨eq ▸ kept,fun x m => ?_⟩
  obtain ⟨bill,le⟩ := b x (eq.symm ▸ m)
  refine ⟨?_,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cheap) _) bill
  simpa only [List.length_append,left.length_eq,right.length_eq] using le

end OpenBudget
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
