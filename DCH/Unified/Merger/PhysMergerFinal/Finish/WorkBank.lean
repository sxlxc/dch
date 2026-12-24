module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DecisionPorts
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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

structure LaneInputs (M : ℕ) where
  markers : Source (Space M) := .nil
  endMarkers : Source (Space M) := .nil
  guards : Source (Space M) := .nil
  endGuards : Source (Space M) := .nil
  gaps : Source (Space M) := .nil
  dirty : Source (Space M) := .nil
  limit : Source (Space M) := .nil
  clipped : Source (Space M) := .nil
  stop : Source (Space M) := .nil

def LaneInputs.provided (j : LaneInputs M) (r : Fin (Space M) → Word) : Sources :=
  ⟨j.markers.value r,j.endMarkers.value r,j.guards.value r,j.endGuards.value r,j.gaps.value r⟩

def ends (a b : Source (Space M)) : Fin 16 → Source (Space M) :=
  ![a,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,b,.nil,.nil,.nil,.nil,.nil]

theorem ends_eq (a b : Source (Space M)) (r : Fin (Space M) → Word) :
    Dock.data (ends a b) r = endReg (a.value r) (b.value r) := by
  funext i;fin_cases i <;> rfl

def cutFingers (M : ℕ) (d : Bool) (i : Fin 16) : Source (Space M) :=
  .copy (origin M (choiceIx d (Fin.castAdd 16 i)))

def trimFingers (M : ℕ) (d : Bool) (i : Fin 16) : Source (Space M) :=
  .copy (origin M (choiceIx d (Fin.natAdd 16 i)))

def picked (q : Routed r y events div initial final s a elapsed work) :
    (d : Bool) → Choice job d
  | false => q.selected.low
  | true => q.selected.high

theorem cut_eq (d : Bool) :
    Dock.data (cutFingers M d) (signals q v) = (picked q d).fingers := by
  funext i
  refine (earlier q v _).trans ((choiceIx_eq q d _).trans ?_)
  cases d <;> exact Banks.left_reg ..

theorem trim_eq (d : Bool) :
    Dock.data (trimFingers M d) (signals q v) = trimReg (picked q d).vs := by
  funext i
  refine (earlier q v _).trans ((choiceIx_eq q d _).trans ?_)
  cases d <;> exact Banks.right_reg ..

def LaneInputs.route (j : LaneInputs M) (d : Bool) : Fin RenewPrep.WorkWidth → Source (Space M) :=
  append (cutFingers M d) (append (trimFingers M d)
    (append (append (ends (trimFingers M d 6) .nil) (ends j.markers j.endMarkers))
      (append (ends j.guards j.endGuards) (ends j.gaps .nil))))

theorem start_eq (d : Bool) :
    (trimFingers M d 6).value (signals q v) = RenewPrep.head (picked q d).vs .nil := by
  refine (congrFun (trim_eq q v d) 6).trans ?_
  cases (picked q d).vs <;> rfl

theorem work_eq (d : Bool) (z : (picked q d).Input) (j : LaneInputs M)
    (src : j.provided (signals q v) = z.feed) (g : Heap) :
    Dock.data (j.route d) (signals q v) = (z.work g).reg := by
  simp only [LaneInputs.route,append_eq,cut_eq,trim_eq,ends_eq,start_eq]
  rw [Choice.Input.work,← src]
  rfl

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
