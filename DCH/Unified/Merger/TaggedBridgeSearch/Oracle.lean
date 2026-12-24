module

public import DCH.Unified.Merger.TaggedBridgeSearch.Dispatch
import all DCH.Unified.Merger.PointerBridgeSearch.Oracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open PerturbCmp (activePool decidePred polyCmpX predClock)
open CertRefine MergerInit.Machine
open MergerBands.Banks (right_runs)
variable {s : Mem} {ta tb : ℕ → Word}

theorem oracleCall_tagged_runs {a b az A B z jump st} (ok : TaggedState ta tb s a b az A B z jump st)
    {gi gj : ℕ} (valid : st.Valid A.length B.length gi gj) :
    Exec oracleCall s (tested s (oracle A B z st)) (dirClock+8) := by
  refine ⟨rfl,fun e g => ?_⟩
  let g₁ := Function.update g dirU (s.reg 0)
  let g₂ := Function.update g₁ dirV (s.reg 1)
  let g₃ := Function.update g₂ dirZ (s.reg 2)
  have hu : g₃ dirU = .ptr (a st.left.atIndex) := by
    simpa [g₃,g₂,g₁,dirU,dirV,dirZ,dirReg,current] using ok.left.ptr
  have hv : g₃ dirV = .ptr (b st.right.atIndex) := by
    simpa [g₃,g₂,dirV,dirZ,dirReg,current] using ok.right.ptr
  have hz : g₃ dirZ = .ptr az := by simp [g₃,ok.sep]
  obtain ⟨v,run,heap,out,_⟩ := directionRoutine_runs ⟨g₃,s.heap⟩ _ _ _ _ _ _ hu hv hz
    (ok.rowsA.neighborsRow (valid.1.2.trans_le valid.2.2.1))
    (ok.rowsB.neighborsRow (valid.2.2.2.1.2.trans_le valid.2.2.2.2.2)) ok.rowsZ
  have call := right_runs (a:=(s.extend e).reg) run
  rw [heap] at call
  have back := receive s e v.reg
  rw [out] at back
  have all := Routine.seq_runs (port 8) (send s e g 0 dirU)
    (Routine.seq_runs (port 8) (send s e g₁ 1 dirV)
      (Routine.seq_runs (port 8) (send s e g₂ 2 dirZ)
        (Routine.seq_runs (port 8) call back)))
  refine ⟨e,v.reg,all.mono (by omega) ?_⟩
  change max s.size (max s.size (max s.size (max s.size s.size))) ≤ s.size
  simp

theorem after_tagged_test {a b az A B z jump st} (ok : TaggedState ta tb s a b az A B z jump st)
    (c : Constants s) (m : BridgeMove) :
    TaggedState ta tb (tested s m) a b az A B z jump st ∧ Constants (tested s m) ∧
    (tested s m).reg 3 = .scalar (moveCode m) := by
  have save (r : R) (ne : r ≠ 3) : (tested s m).reg r = s.reg r := by
    simp [tested,Store.put,ne]
  refine ⟨⟨⟨(save _ (by decide)).trans ok.left.ptr,fun d =>
    (save _ (by cases d <;> decide)).trans (ok.left.limits d)⟩,
    ⟨(save _ (by decide)).trans ok.right.ptr,fun d =>
    (save _ (by cases d <;> decide)).trans (ok.right.limits d)⟩,
    (save _ (by decide)).trans ok.sep,ok.rowsA,ok.rowsB,ok.rowsZ⟩,
    ⟨(save _ (by decide)).trans c.lt,(save _ (by decide)).trans c.nil,
    (save _ (by decide)).trans c.zero,(save _ (by decide)).trans c.one,
    (save _ (by decide)).trans c.two,(save _ (by decide)).trans c.three⟩,?_⟩
  simp [tested,Store.put]

end DCH.Unified.Merger.TaggedBridgeSearch
