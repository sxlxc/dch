module
public import DCH.Unified.Merger.DisjointCoreWindow.CutGeometry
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

open SymbolicApply TaggedLane
open FingerTree24Mut (Step)

abbrev ProbeStore := Store MarkRegs 10
variable {s t : ProbeStore} {c : Choice} {hi : Loc} {pre vs post : List Loc}

def supportedBy (c : Choice) (p : TaggedPoint) :=
  ∃ i k, c = some (i,k) ∧ strictlyAbove p k = true

def probe : Routine MarkRegs 10 := .seq nilReg (testCandRoutine cand1Reg)
  (rRead patchCurReg 4 patchCurReg)

structure Testing (s : ProbeStore) (hi : Loc) (c : Choice) : Prop where
  nil : s.reg nilReg = .nil
  one : s.reg oneReg = .scalar 1
  stop : s.reg tmpReg = .ptr hi.node
  cand : CandStored s.heap (s.reg cand1Reg) c

theorem step_ne (w : Word) (c : Choice) (p : TaggedPoint) :
    stepOwner w c p ≠ .nil ↔ w ≠ .nil ∨ supportedBy c p := by
  by_cases empty : w = .nil
  · cases c with
    | none => simp [empty,stepOwner,supportedBy]
    | some pair =>
      obtain ⟨i,k⟩ := pair
      cases eq : strictlyAbove p k <;> simp [stepOwner,empty,supportedBy,eq]
  simp [stepOwner,empty]

theorem probe_runs {v : Loc} {row : Row} (inv : Testing s hi c)
    (cur : s.reg patchCurReg = .ptr v.node)
    (pt : TaggedPointRow s.heap v.node v.point) (rd : s.heap.lookup v.node = some row) :
    ∃ t, probe.Runs s t (29 + predClock polyOrient) s.size ∧ t.heap = s.heap ∧
      Testing t hi c ∧ t.reg patchCurReg = row 4 ∧
      (t.reg winnerReg ≠ .nil ↔ s.reg winnerReg ≠ .nil ∨ supportedBy c v.point) := by
  obtain ⟨u,go,hp,win,keep⟩ := testCandRoutine_runs cand1Reg
    (by simp [cand1Reg,markReg]) (by simp [cand1Reg,markReg])
    s _ _ _ inv.nil inv.one cur pt inv.cand
  have same (i : Fin 11) (a : i.val ≠ 5) (b : i.val ≠ 9) (d : i.val ≠ 10) :=
    keep i a b d
  have pos : u.reg patchCurReg = .ptr v.node :=
    (same 0 (by decide) (by decide) (by decide)).trans cur
  have read := rRead_runs u patchCurReg 4 patchCurReg pos (hp.symm ▸ rd : u.heap.lookup v.node = some row)
  have sz : u.size = s.size := congrArg (fun k : Heap => k.keys.card) hp
  have saved (i : Fin 11) (ne : i ≠ 0) :
      (u.put patchCurReg (row 4)).reg (markReg i) = u.reg (markReg i) := by
    simp [Store.put,patchCurReg,markReg,ne]
  refine ⟨_,(Routine.seq_runs nilReg go read).mono (by omega) (max_le le_rfl sz.le),hp,
    ⟨?_,?_,?_,?_⟩,by simp [Store.put],?_⟩
  · exact (saved 6 (by decide)).trans
      ((same 6 (by decide) (by decide) (by decide)).trans inv.nil)
  · rw [oneReg,saved 7 (by decide)]
    exact (same 7 (by decide) (by decide) (by decide)).trans inv.one
  · rw [SymbolicApply.tmpReg,saved 8 (by decide)]
    exact (same 8 (by decide) (by decide) (by decide)).trans inv.stop
  · rw [cand1Reg,saved 2 (by decide)]
    change CandStored u.heap (u.reg (markReg 2)) _
    rw [hp,same 2 (by decide) (by decide) (by decide)]
    exact inv.cand
  rw [winnerReg,saved 5 (by decide)]
  change u.reg winnerReg ≠ .nil ↔ _
  rw [win,step_ne];rfl

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
