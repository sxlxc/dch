module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublishCopy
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
open BackPrep (Source storeReg)
open RegisterMap (gather store)
open WireToBack (WireToBackWidth)
variable {M : ℕ} {r : Frame (A M)}
  (q : Routed r y events div initial final s a elapsed work) (z : Lookup M)

def derived (q : Routed r y events div initial final s a elapsed work) :=
  store (rims M) q.output.reg ⟨edges job,q.output.heap⟩

theorem form_runs : (form M).Runs q.output (derived q) formCost y.size := by
  have go := Dock.load_runs _ _ (rims_off M) nilIx exterior (s:=q.output) q.nil_ q.edges_run
  rw [max_self,q.size] at go
  exact go

def callers (q : Routed r y events div initial final s a elapsed work) :=
  storeReg q.packet (edges job)

theorem reading_eq : (derived q).reg ∘ reading M = callers q := read_store ..

def Lookup.start (q : Routed r y events div initial final s a elapsed work) (z : Lookup M) :
    Store M 10 := ⟨Dock.data z.args (callers q),q.output.heap⟩

def filled (q : Routed r y events div initial final s a elapsed work) (v : Fin M → Word) :=
  store (members M) (derived q).reg ⟨v,q.output.heap⟩

theorem read_runs {v : Fin M → Word} {n : ℕ}
    (ev : z.call.Runs (z.start q) ⟨v,q.output.heap⟩ n y.size) :
    z.read.Runs (derived q) (filled q v) (Dock.cost fromRim z.args + 1 + n) y.size := by
  have nil : (derived q).reg (reading M fromRim) = .nil := by
    refine (congrFun (reading_eq q) _).trans ?_
    exact (Banks.left_reg q.packet (edges job) ∅ nilIx).trans q.nil_
  have go := Dock.load_runs _ _ (members_off M) fromRim z.args (s:=derived q) nil
    (c:=z.call) (t:=⟨v,q.output.heap⟩) (time:=n) (peak:=y.size)
    (by rw [reading_eq];exact ev)
  exact go.mono le_rfl (max_le q.size.le le_rfl)

theorem signals_eq (v : Fin M → Word) :
    (filled q v).reg ∘ supplying M = signals q v := by
  have undo_eq : (filled q v).reg ∘ undo M = journal q := by
    funext i
    have lt : i.val < extraSpace M := i.isLt.trans_le (Nat.le_add_right ..)
    rw [Function.comp_apply,journal,dite_eq_left lt]
    refine (RegisterMap.outside (members M) (derived q).reg v
      (fun k => (log_off M i (Fin.natAdd 8 (Fin.castAdd _ k))).symm)).trans ?_
    exact RegisterMap.outside (rims M) q.output.reg (edges job)
      (fun k => (log_off M i (Fin.castAdd _ k)).symm)
  rw [supplying,union_read,undo_eq,filled,aligned,read_store,reading_eq]
  rfl

private theorem empty_wire (b : Bool) (j : Bool → LaneInputs M) (v : Fin (Space M) → Word) :
    Dock.data (loadArgs b j) v blankIx = .nil := by
  rw [loadArgs,append_eq]
  refine (Banks.right_reg (Dock.data (backArgs b j) v) (Dock.data (firstArg M 24 0) v) ∅ 8).trans ?_
  rfl

theorem place_runs (v : Fin M → Word) :
    ∃ t, (z.place b).Runs (filled q v) t
      (transferCost (origin M nilIx) blankIx (loadArgs b z.inputs)) y.size ∧
      bank t = resultStore q v z.inputs := by
  have nil : (filled q v).reg (supplying M (origin M nilIx)) = .nil :=
    (congrFun (signals_eq q v) _).trans ((earlier q v _).trans q.nil_)
  obtain ⟨t,run,eq⟩ := transfer_runs _ _ (hold_off M) _ (send_off M) (origin M nilIx)
    blankIx (loadArgs b z.inputs) (filled q v) nil (empty_wire ..)
  rw [signals_eq] at eq
  exact ⟨_,run.mono le_rfl q.size.le,eq.trans (result_eq q v z.inputs)⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
