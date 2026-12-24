module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FeedScan
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.UniformOuter
import Mathlib.Tactic

/-! Load the recorded source nodes into thirty-two scratch registers, immediately overwritten by the second sweep. -/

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


namespace TicketFeed
open RegisterMap (words inside outside store gather)
open Ticket (address)
variable (source : Fin 32 ↪ Fin N)

def bank : Fin 32 ↪ Fin (width (Reserve N)) where
  toFun i := sweepMap N (address i)
  inj' := by
    intro i j eq
    have e := congrArg Fin.val ((sweepMap _).injective eq)
    change R_tp + i.val = R_tp + j.val at e
    exact Fin.ext (Nat.add_left_cancel e)

theorem off (i j) : (source.trans (spareMap N)) i ≠ bank j :=
  (separate_sweep N (address j) (source i)).symm

def prepared (r : Finish.State (Reserve N)) :=
  store bank r.reg (gather (source.trans (spareMap N)) r)

abbrev startup (r : Finish.State (Reserve N)) := scratch (prepared source r)

def restore (code : Refine.Code) : Routine (width (Reserve N)) 10 :=
  .seq (Finish.arg (Reserve N) 19)
    (Dock.fill (source.trans (spareMap N)) bank (off source) 4 BackPrep.Source.copy)
    (RegisterMap.program code (sweepMap N))

theorem notes (r : Finish.State (Reserve N)) :
    Ticket.journal (startup source r) = r.reg ∘ (source.trans (spareMap N)) := by
  funext i;exact inside bank _ _ i

theorem active_same (r : Finish.State (Reserve N)) :
    active (arena (middle (prepared source r))) = active (arena (middle r)) := by
  refine (Store.mk.injEq ..).mpr ⟨?_,rfl⟩
  funext i
  have key (s : Finish.State (Reserve N)) :
      s.reg (sweepMap N (Refine.main i)) = (active (arena (middle s))).reg i := by
    rw [sweepMap_base];rfl
  change (active (arena (middle (prepared source r)))).reg i = (active (arena (middle r))).reg i
  rw [←key,←key]
  apply outside
  intro j eq
  have e := congrArg Fin.val ((sweepMap _).injective eq)
  change R_tp + j.val = i.val at e
  omega

theorem same_return (r : Finish.State (Reserve N)) (y e) :
    returnFrom (prepared source r) y e = returnFrom r y e := by
  refine (Store.mk.injEq ..).mpr ⟨?_,rfl⟩
  funext i
  by_cases m : ∃ j, sweepMap N j = i
  · obtain ⟨j,rfl⟩ := m
    exact (inside (sweepMap N) _ _ j).trans (inside (sweepMap N) _ _ j).symm
  have away : ∀ j, sweepMap N j ≠ i := fun j h => m ⟨_,h⟩
  exact (outside (sweepMap N) _ _ away).trans ((outside bank _ _ (fun j => away (address j))).trans
    (outside (sweepMap N) _ _ away).symm)

theorem restore_runs {r : Finish.State (Reserve N)} {code : Refine.Code} {k bound : ℕ}
    (zero : r.reg ((source.trans (spareMap N)) 4) = .nil)
    (run : code.Runs (Refine.packed (active (arena (middle r))) (startup source r))
      (Refine.packed y final) k bound) :
    (restore source code).Runs r (returnFrom r y final) (200+k) bound := by
  rw [←active_same source] at run
  have load := Dock.fill_runs (source.trans (spareMap N)) bank (off source) 4 BackPrep.Source.copy r zero
  have call := mount_reverse (s:=prepared source r) run
  rw [same_return] at call
  have step : Dock.cost (4 : Fin 32) BackPrep.Source.copy ≤ 199 := by decide
  exact (Routine.seq_runs _ load call).mono (by omega) (max_le call.input_size le_rfl)

end TicketFeed
end DCH.Unified.Merger.PhysMergerFinal.Finish
