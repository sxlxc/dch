module
public import DCH.Unified.Merger.DisjointCoreWindow.DistinctCandidates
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

open FingerTree24Mut (Step)
open SymbolicApply

def clearDuplicate (i j : Fin MarkRegs) : Step MarkRegs 10 := .ifEq i j (.clear i) (.copy i i)

def dedup : Step MarkRegs 10 := .seq (clearDuplicate cand0Reg cand1Reg)
  (.seq (clearDuplicate cand2Reg cand1Reg) (clearDuplicate cand2Reg cand0Reg))

variable {s : ProbeStore} {l m r : Choice} {h : Heap} {a b : Word}

theorem stored_word (rd : CandStored h a l) : a = word l := by
  rcases l with _|⟨i,k⟩
  · exact rd
  exact rd.1

theorem drop_stored (rd : CandStored h a l) (d : Choice) :
    CandStored h (word (dropSame l d)) (dropSame l d) := by
  unfold dropSame
  split
  · exact rfl
  rwa [← stored_word rd]

theorem clearDuplicate_exec (i j : Fin MarkRegs) (left : s.reg i = word l) (right : s.reg j = word m) :
    (clearDuplicate i j).exec s = some (s.put i (word (dropSame l m))) := by
  by_cases eq : word l = word m
  · simp [clearDuplicate,Step.exec,left,right,dropSame,eq];rfl
  simp [clearDuplicate,Step.exec,left,right,dropSame,eq]

def filtered (s : ProbeStore) (l m r : Choice) :=
  ((s.put cand0Reg (word (dropSame l m))).put cand2Reg
    (word (dropSame r m))).put cand2Reg (word (third l m r))

theorem dedup_exec (left : CandStored s.heap (s.reg cand0Reg) l)
    (mid : CandStored s.heap (s.reg cand1Reg) m) (right : CandStored s.heap (s.reg cand2Reg) r) :
    let t := filtered s l m r
    dedup.exec s = some t ∧ t.reg patchCurReg = s.reg patchCurReg ∧
    CandStored t.heap (t.reg cand0Reg) (dropSame l m) ∧
    CandStored t.heap (t.reg cand1Reg) m ∧ CandStored t.heap (t.reg cand2Reg) (third l m r) := by
  let u := s.put cand0Reg (word (dropSame l m))
  let v := u.put cand2Reg (word (dropSame r m))
  have a : u.reg cand2Reg = word r := by
    simpa +decide [u,Store.put,cand0Reg,cand2Reg,markReg] using stored_word right
  have b : u.reg cand1Reg = word m := by
    simpa +decide [u,Store.put,cand0Reg,cand1Reg,markReg] using stored_word mid
  have c : v.reg cand0Reg = word (dropSame l m) := by
    simp +decide [v,u,Store.put,cand0Reg,cand2Reg,markReg]
  have e : v.reg cand2Reg = word (dropSame r m) := by simp [v,Store.put]
  have first := clearDuplicate_exec _ _ (stored_word left) (stored_word mid)
  have second := clearDuplicate_exec _ _ a b
  have last := clearDuplicate_exec _ _ e c
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [dedup,Step.exec,first,Option.bind_some,Step.exec,second,Option.bind_some,last]
    rfl
  · simp +decide [filtered,Store.put,patchCurReg,cand0Reg,cand2Reg,markReg]
  · simpa +decide [filtered,Store.put,cand0Reg,cand2Reg,markReg] using drop_stored left m
  · simpa +decide [filtered,Store.put,cand0Reg,cand1Reg,cand2Reg,markReg] using mid
  simpa [filtered,Store.put,third] using drop_stored (drop_stored right m) (dropSame l m)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
