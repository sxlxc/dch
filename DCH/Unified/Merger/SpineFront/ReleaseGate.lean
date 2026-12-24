module
public import DCH.Unified.Merger.SpineFront.ReleaseFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Release
open CutList

def checkCenter : Routine 140 10 :=
  ifEq 132 0 (.skip _ _) (ifEq 132 131 (.skip _ _) (ifEq 132 133 (.skip _ _) releasePinned))

def eligible (s : Machine) :=
  s.reg 132 ≠ s.reg 0 ∧ s.reg 132 ≠ s.reg 131 ∧ s.reg 132 ≠ s.reg 133

def takeCenter : Routine 140 10 := .seq 19 (rClear 0) checkCenter

variable {s t : Machine} {x : Data} {a : Anchors} {lo hi : Loc}
  {pkt : Word}

theorem check_yes (yes : eligible s) (go : releasePinned.Runs s t 28 s.size) :
    checkCenter.Runs s t 31 s.size := by
  exact (ifEq_false yes.1 (ifEq_false yes.2.1 (ifEq_false yes.2.2 go))).mono le_rfl
    (by simp)

theorem check_no (no : ¬ eligible s) : checkCenter.Runs s s 31 s.size := by
  have stop := Routine.skip_runs s
  by_cases e : s.reg 132 = s.reg 0
  · exact (ifEq_true e stop).mono (by decide) (by simp)
  by_cases l : s.reg 132 = s.reg 131
  · exact (ifEq_false e (ifEq_true l stop)).mono (by decide) (by simp)
  have r : s.reg 132 = s.reg 133 := by by_contra h;exact no ⟨e,l,h⟩
  exact (ifEq_false e (ifEq_false l (ifEq_true r stop))).mono (by decide) (by simp)

theorem eligible_iff (cand : Candidates (bank s) x lo a.pivot hi pkt) :
    eligible (s.put 0 .nil) ↔ Needed a lo hi false := by
  change (s.reg 132 ≠ .nil ∧ s.reg 132 ≠ s.reg 131 ∧ s.reg 132 ≠ s.reg 133) ↔ _
  rw [show s.reg 132 = _ from cand.center,show s.reg 131 = _ from cand.west,
    show s.reg 133 = _ from cand.east]
  unfold Needed
  cases a.pivot.shortcut <;> cases lo.shortcut <;> cases hi.shortcut <;> simp [optPtr]

theorem center_yes (cand : Candidates (bank s) x lo a.pivot hi pkt)
    (yes : Needed a lo hi false) (go : releasePinned.Runs (s.put 0 .nil) t 28 s.size) :
    takeCenter.Runs s t 33 s.size :=
  (Routine.seq_runs 19 (rClear_runs s 0) (check_yes ((eligible_iff cand).mpr yes) go)).mono
    le_rfl (by simp [Store.size,Store.put])

theorem center_no (cand : Candidates (bank s) x lo a.pivot hi pkt)
    (no : ¬ Needed a lo hi false) :
    takeCenter.Runs s (s.put 0 .nil) 33 s.size :=
  (Routine.seq_runs 19 (rClear_runs s 0) (check_no (mt (eligible_iff cand).mp no))).mono
    le_rfl (by simp [Store.size,Store.put])

open SymbolicApply

def alivePort := Fin.natAdd 140 (markBank centerAliveReg)
def zeroPort := Fin.natAdd 140 (markBank nilReg)

def takeCut : Routine (140+R_win) 10 :=
  Routine.seq (Fin.castAdd R_win (19 : Fin 140)) (rConst 0 zeroPort)
    (ifEq alivePort zeroPort (takeCenter.bank R_win) (.skip _ _))

end Release

end DCH.Unified.Merger.SpineFront
