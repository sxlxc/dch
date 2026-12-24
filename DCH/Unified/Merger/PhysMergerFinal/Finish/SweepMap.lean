module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Prefix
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

open Start.Refinement (Whole pick)
open Mixed.Sweep (Wide)
abbrev depth (N : ℕ) := (R_win+R_tp)+N
abbrev Reserve (N : ℕ) := room (depth N)

def sweepMap (N : ℕ) : Fin (R_tp+(R_win+R_tp)) ↪ Fin (width (Reserve N)) where
  toFun i := ⟨Whole + R_win + i.val,by
    have h := i.isLt
    unfold width extra Reserve room Slots depth Wide Mixed.Sweep.N
    omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def reverseInput (s : State (Reserve N)) := RegisterMap.gather (sweepMap N) s
def scratch (s : State (Reserve N)) : Refine.Scratch := (reverseInput s).extra

theorem sweepMap_base (N : ℕ) (i : Fin R_tp) :
    sweepMap N (Refine.main i) = entryMap (depth N) (pick (Fin.natAdd Whole i)) := by
  apply Fin.ext
  change Whole + R_win + i.val =
    if Whole + i.val < Whole then Whole + i.val else Whole + i.val + R_win
  split <;> omega

theorem mapped (s : State (Reserve N)) :
    reverseInput s = Refine.packed (active (arena (middle s))) (scratch s) := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change (reverseInput s).reg (Refine.main j) = (Banks.store
      (active (arena (middle s))).reg (scratch s) s.heap).reg (Fin.castAdd (R_win+R_tp) j)
    rw [Banks.left_reg]
    change s.reg (sweepMap N (Refine.main j)) = _
    rw [sweepMap_base];rfl
  exact (Banks.right_reg (active (arena (middle s))).reg (scratch s) s.heap j).symm

def returnFrom {N : ℕ} (s : State (Reserve N)) (y : DisjointCoreTwoPhase.State)
    (e : Refine.Scratch) : State (Reserve N) :=
  RegisterMap.store (sweepMap N) s.reg (Refine.packed y e)

theorem mount_reverse {s : State (Reserve N)} {y : DisjointCoreTwoPhase.State}
    {e : Refine.Scratch} {n k : ℕ} {code : Refine.Code}
    (go : code.Runs (Refine.packed (active (arena (middle s))) (scratch s))
      (Refine.packed y e) n k) :
    (RegisterMap.program code (sweepMap N)).Runs s (returnFrom s y e) n k := by
  rw [← mapped] at go
  have run := RegisterMap.runs code (sweepMap N) s.reg go
  rw [reverseInput, RegisterMap.store_gather] at run
  exact run

end DCH.Unified.Merger.PhysMergerFinal.Finish
