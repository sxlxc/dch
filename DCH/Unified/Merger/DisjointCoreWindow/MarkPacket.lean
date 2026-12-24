module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open SymbolicApply
open TieBookWrapper (Mem)

abbrev Choice := Option (ℕ × SymShortcut)
def win (i : Fin 124) : Fin R_win := Fin.castAdd spare i

theorem mark_room : MarkRegs ≤ spare := by
  unfold spare
  apply le_trans _ (MergerReplace.allowance _).property
  unfold ApplyRegs
  omega

def markBank : Fin MarkRegs ↪ Fin R_win where
  toFun i := Fin.natAdd 124 (Fin.castLE mark_room i)
  inj' := by intro i j e;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem separate_mark (i : Fin 124) (j : Fin MarkRegs) : win i ≠ markBank j := by
  intro e
  have val : i.val = 124 + j.val := congrArg Fin.val e
  omega

def loadCandidates : Step R_win 10 := .seqList [
  .copy (win 34) (markBank patchCurReg),.copy (win 45) (markBank cand0Reg),
  .copy (win 46) (markBank cand1Reg),.copy (win 47) (markBank cand2Reg)]

def markPacketRoutine : Routine R_win 10 :=
  .seq (win 0) (loadCandidates.toRoutine (win 0)) (RegisterMap.program markPatchRoutine markBank)

variable {s : Store R_win 10} {c₀ c₁ c₂ : Choice} {b : Bool} {xs : List Point} {f : Heap}
  {v : Wide}

theorem loadCandidates_exec (s : Store R_win 10) :
    ∃ y, loadCandidates.exec s = some y ∧ y.heap = s.heap ∧
      (∀ i, y.reg (win i) = s.reg (win i)) ∧
      y.reg (markBank patchCurReg) = s.reg (win 34) ∧
      y.reg (markBank cand0Reg) = s.reg (win 45) ∧
      y.reg (markBank cand1Reg) = s.reg (win 46) ∧ y.reg (markBank cand2Reg) = s.reg (win 47) := by
  let y := (((s.put (markBank patchCurReg) (s.reg (win 34))).put (markBank cand0Reg)
    (s.reg (win 45))).put (markBank cand1Reg) (s.reg (win 46))).put (markBank cand2Reg) (s.reg (win 47))
  refine ⟨y,?_,rfl,?_,?_,?_,?_,?_⟩
  · simp [loadCandidates,Step.seqList,Step.exec,Store.put,y,separate_mark]
  · intro i;simp [y,Store.put,separate_mark]
  all_goals simp +decide [y,Store.put,patchCurReg,cand0Reg,cand1Reg,cand2Reg,markReg]

theorem markPacketRoutine_runs
    (idx : IndexedPatch (v.base (R:=16) (K:=19))
      ((mainBank s).base (R:=16) (K:=19)) b xs f)
    (head : (mainBank s).reg 34 = v.reg 10)
    (l : CandStored s.heap (s.reg (win 45)) c₀)
    (m : CandStored s.heap (s.reg (win 46)) c₁)
    (r : CandStored s.heap (s.reg (win 47)) c₂) :
    ∃ t, ∃ ps : MarkList, markPacketRoutine.Runs s t (18 + xs.length * (markStepClock + 2) + 1) s.size ∧
      ps.map Prod.snd = packet false b xs ∧ ps.length = xs.length ∧
      t.heap = patchMarkedHeap c₀ c₁ c₂ s.heap ps ∧ t.size = s.size ∧
      t.reg (markBank centerAliveReg) = .scalar (if centerSurvived c₀ c₁ c₂ ps then 1 else 0) ∧
      (∀ i, t.reg (win i) = s.reg (win i)) := by
  obtain ⟨ps,pts,len,top,rows⟩ := idx.markable
  obtain ⟨y,ev,hp,save,cur,c,d,e⟩ := loadCandidates_exec s
  have init : (loadCandidates.toRoutine (win 0)).Runs s y 7 s.size := (Step.sound _ _ ev).1
  let w := RegisterMap.gather markBank y
  have eq : w.heap = s.heap := hp
  obtain ⟨t,go,heap,size,_,_,_,alive,_⟩ := markPatchRoutine_runs w ps c₀ c₁ c₂
    (cur.trans (head.trans top)) (by rw [eq];exact c.symm ▸ l)
    (by rw [eq];exact d.symm ▸ m) (by rw [eq];exact e.symm ▸ r) (by rw [eq];exact rows)
  have call := RegisterMap.runs _ markBank y.reg go
  unfold w at call
  rw [RegisterMap.store_gather,len] at call
  have sz : y.size = s.size := congrArg (fun q : Heap => q.keys.card) hp
  rw [eq] at heap
  have same : w.size = s.size := sz
  refine ⟨_,ps,(Routine.seq_runs (win 0) init call).mono
    (by unfold markInitClock;omega) (max_le le_rfl sz.le),pts,len,heap,size.trans same,
    (RegisterMap.inside markBank y.reg t.reg _).trans alive,?_⟩
  intro i
  exact (RegisterMap.outside markBank y.reg t.reg (fun j => (separate_mark i j).symm)).trans (save i)

end DCH.Unified.Merger.DisjointCoreWindow
