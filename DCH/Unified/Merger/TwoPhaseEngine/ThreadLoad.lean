module
public import DCH.Unified.Merger.TwoPhaseEngine.ThreadCleanup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open FingerTree24Mut (Step)
open SpineCore.Init
namespace Publish

def cursor (d : Bool) : Step R_tp 10 := .seqList [
  .copy (slot (if d then arg 3 else cell 31)) (port 1),
  .copy (slot (if d then cell 31 else arg 3)) (port 2),
  .clear (port 3),.const 0 (port 6),.clear (port 8)]

def load : Machine := ifEq (slot (cell 32)) (slot (arg 9))
  ((cursor false).toRoutine (port 27)) ((cursor true).toRoutine (port 27))

def order (s : State) := decide (saved s (cell 32) ≠ saved s (arg 9))
def ready (s : State) (d : Bool) :=
  let t := (s.put (port 1) (saved s (if d then arg 3 else cell 31))).put
    (port 2) (saved s (if d then cell 31 else arg 3))
  ((t.put (port 3) .nil).put (port 6) (.scalar 0)).put (port 8) .nil

variable {sta edit : List SiteData} {s : State}

theorem load_runs (first : saved s (cell 31) = ptr sta) (last : saved s (arg 3) = ptr edit) :
    let d := order s
    let t := ready s d
    load.Runs s t 10 s.size ∧ saved t = saved s ∧
    At (queueMem t) none (pick d sta edit) (pick (!d) sta edit) (s.reg (port 0)) (s.reg (port 9)) := by
  intro d t
  have ev : (cursor d).exec s = some t := by
    simp (disch := first | exact apart _ _ | apply Fusion.ports;decide)
      [cursor,Step.exec,Step.seqList,Store.put,t,ready]
    rfl
  have go := (Step.sound _ (port 27) ev).1
  refine ⟨?_,?_,?_⟩
  · by_cases eq : s.reg (slot (cell 32)) = s.reg (slot (arg 9))
    · have h : d = false := decide_eq_false (not_not.mpr eq)
      rw [h] at go
      exact (ifEq_true eq go).mono le_rfl (max_le le_rfl le_rfl)
    have h : d = true := decide_eq_true eq
    rw [h] at go
    exact (ifEq_false eq go).mono le_rfl (max_le le_rfl le_rfl)
  · funext i
    change t.reg (slot i) = s.reg (slot i)
    simp [t,ready,Store.put,apart]
  constructor
  all_goals
    first
    | change t.reg (port 1) = ptr _
    | change t.reg (port 2) = ptr _
    | change t.reg (port 3) = optPtr none
    | change t.reg (port 6) = .scalar 0
    | rfl
  all_goals
    simp (disch := apply Fusion.ports;decide) [t,ready,Store.put]
  all_goals cases h : d <;> first | rfl | exact first | exact last

end Publish

end DCH.Unified.Merger.TwoPhaseEngine
