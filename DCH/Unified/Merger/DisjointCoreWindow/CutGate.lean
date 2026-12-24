module
public import DCH.Unified.Merger.DisjointCoreWindow.QueuedRelease
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply
open FingerTree24Mut (Step)

def tests : List (Fin R_win × Fin R_win) :=
  [(win 46,markBank nilReg),(win 46,win 45),(win 46,win 47),
    (markBank centerAliveReg,markBank oneReg)]

def gate : List (Fin R_win × Fin R_win) → Routine R_win 10
  | [] => releaseQueuedCut
  | (i,j)::js => ifEq i j (.skip _ _) (gate js)

def proceed (s : Store R_win 10) (js : List (Fin R_win × Fin R_win)) :=
  ∀ ij ∈ js, s.reg ij.1 ≠ s.reg ij.2

def Needed (a : Anchors) (lo hi : Loc) (alive : Bool) :=
  a.pivot.shortcut ≠ none ∧ a.pivot.shortcut ≠ lo.shortcut ∧
    a.pivot.shortcut ≠ hi.shortcut ∧ alive = false

def setup (s : Store R_win 10) :=
  (s.put (markBank nilReg) .nil).put (markBank oneReg) (.scalar 1)

def retireMarked : Routine R_win 10 := .seq (win 8)
  ((Step.seq (.clear (markBank nilReg)) (.const 1 (markBank oneReg))).toRoutine (win 8))
  (gate tests)

variable {s t : Store R_win 10} {js : List (Fin R_win × Fin R_win)}
  {x : Data} {r : ℕ} {a : Anchors} {lo hi : Loc} {core : Heap} {alive : Bool}

theorem gate_run (yes : proceed s js) (call : releaseQueuedCut.Runs s t 28 s.size) :
    (gate js).Runs s t (28+js.length) s.size := by
  induction js with
  | nil => exact call
  | cons hd js ih =>
    obtain ⟨i,j⟩ := hd
    exact (ifEq_false (yes _ List.mem_cons_self)
      (ih fun ij m => yes ij (.tail _ m))).mono (by simp) (max_le le_rfl le_rfl)

theorem gate_skip (no : ¬ proceed s js) : (gate js).Runs s s (28+js.length) s.size := by
  induction js with
  | nil => simp [proceed] at no
  | cons hd js ih =>
    obtain ⟨i,j⟩ := hd
    by_cases eq : s.reg i = s.reg j
    · exact (ifEq_true eq (Routine.skip_runs s)).mono (by simp;omega) (max_le le_rfl le_rfl)
    have miss : ¬ proceed s js := by
      intro yes
      apply no
      intro v m
      rcases List.mem_cons.mp m with rfl|n
      · exact eq
      exact yes _ n
    exact (ifEq_false eq (ih miss)).mono (by simp) (max_le le_rfl le_rfl)

theorem setup_keep (s : Store R_win 10) (i : Fin 124) :
    (setup s).reg (win i) = s.reg (win i) := by simp [setup,Store.put,separate_mark]

theorem proceed_iff (rd : Ready r x a lo hi s core)
    (bit : s.reg (markBank centerAliveReg) = .scalar (if alive then 1 else 0)) :
    proceed (setup s) tests ↔ Needed a lo hi alive := by
  have eq : (setup s).reg (markBank centerAliveReg) = s.reg (markBank centerAliveReg) := by
    simp +decide [setup,Store.put,centerAliveReg,oneReg,nilReg,markReg]
  have nil : (setup s).reg (markBank nilReg) = .nil := by
    simp +decide [setup,Store.put,oneReg,nilReg,markReg]
  have one : (setup s).reg (markBank oneReg) = .scalar 1 := by simp [setup,Store.put]
  simp only [proceed,tests,List.forall_mem_cons,List.not_mem_nil,false_implies,
    setup_keep,rd.center,rd.left,rd.right,eq,bit,nil,one,Needed]
  cases a.pivot.shortcut <;> cases lo.shortcut <;> cases hi.shortcut <;> cases alive <;>
    simp [optPtr]

theorem finish (run : (gate tests).Runs (setup s) t 32 s.size) :
    retireMarked.Runs s t 36 s.size :=
  (Routine.seq_runs (win 8) (Step.sound _ _ (s:=s) (t:=setup s) rfl).1 run).mono
    le_rfl (max_le le_rfl le_rfl)

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
