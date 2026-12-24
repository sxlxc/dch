module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFlags
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBranch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSchedule
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveWalk
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineRetile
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
set_option maxRecDepth 16384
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


open Boundary
def trial (N : ℕ) : Fin 8 ↪ Fin (count (3+N)) where
  toFun i := bundle N (scanIx (Fin.natAdd 8 i))
  inj' := by
    intro i j e
    have h := congrArg Fin.val ((bundle N).injective e)
    change Wide + (8+i.val) = Wide + (8+j.val) at h
    omega

def pick (N : ℕ) (east : Bool) (code : Bool → Routine (count (3+N)) 10) :=
  branch (trial N) (bundle N (argIx (if east then 6 else 7)))
    (bundle N (argIx (if east then 127 else 126))) east code

def choose (N : ℕ) (code : Bool → Bool → Routine (count (3+N)) 10) :=
  pick N false (fun west => pick N true (code west))

variable {left right d : Bool} {t : Frame (3+N)} {k limit : ℕ}

private theorem data_scan (j : Fin Wide) (i : Fin 16) : dataIx j ≠ scanIx i := by
  intro bad
  have h := congrArg Fin.val bad
  change j.val = Wide + i.val at h
  exact j.isLt.not_ge (h.symm ▸ Nat.le_add_right ..)

theorem pick_runs {code : Bool → Routine (count (3+N)) 10}
    (flagged : Tested q d left) (run : (code left).Runs q.output t k limit) :
    (pick N d code).Runs q.output t (36+k) limit := by
  apply branch_runs _ _ _ _ _ _ run
  · intro i
    change q.packet (scanIx (Fin.natAdd 8 i)) = .nil
    rw [q.stamp]
    fin_cases i <;> rfl
  · intro eq
    exact data_scan _ _ ((bundle N).injective eq)
  · have same : flagInput q d = localInput (q.packet (argIx (if d then 6 else 7)))
        (q.packet (argIx (if d then 127 else 126))) q.output.heap := by
      apply (Store.mk.injEq ..).mpr
      refine ⟨?_,rfl⟩
      funext i; fin_cases i <;> rfl
    unfold Tested at flagged
    rw [same] at flagged
    exact flagged

def dispatchFee := 72

theorem choose_runs {code : Bool → Bool → Routine (count (3+N)) 10}
    (west : Tested q false left) (east : Tested q true right)
    (run : (code left right).Runs q.output t k limit) :
    (choose N code).Runs q.output t (dispatchFee+k) limit := by
  rw [show dispatchFee+k = 36 + (36 + k) by unfold dispatchFee;omega]
  exact pick_runs q west (pick_runs q east run)

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
