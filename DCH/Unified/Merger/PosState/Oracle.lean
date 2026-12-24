module

public import DCH.Unified.Merger.PosState.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState.SearchProof
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical
open PointerBridgeSearch
open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

open MergerBands.Banks (right store left_reg right_reg put_right put_left right_runs)
variable {s : Mem}

private theorem send (s : Mem) (e : Extra) (g : Aux) (i : R) (j : Fin DirRegs) :
    (rCopy (port i) (aux j)).Runs (packed s e g)
      (packed s e (Function.update g j (s.reg i))) 1 s.size := by
  have go := rCopy_runs (packed s e g) (port i) (aux j)
  rw [packed_port,show (packed s e g).put (aux j) (s.reg i) =
    packed s e (Function.update g j (s.reg i)) from put_right ..] at go
  exact go

private theorem receive (s : Mem) (e : Extra) (g : Aux) :
    (rCopy (aux dirOut) rOut).Runs (packed s e g)
      (packed (s.put 3 (g dirOut)) e g) 1 s.size := by
  have go := rCopy_runs (packed s e g) (aux dirOut) rOut
  rw [show (packed s e g).reg (aux dirOut) = g dirOut from right_reg ..] at go
  have eq : (packed s e g).put rOut (g dirOut) = packed (s.put 3 (g dirOut)) e g := by
    change (store (s.extend e).reg g s.heap).put (Fin.castAdd DirRegs (low 3)) _ = _
    rw [put_left]
    have h : (s.extend e).put (low 3) (g dirOut) = (s.put 3 (g dirOut)).extend e :=
      put_left ..
    exact congrArg (fun x => Store.extend x g) h
  rw [eq] at go
  exact go

theorem linked_oracleCall_runs {a b az A B z jump st} (ok : ReadyState s a b az A B z jump st)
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

theorem linked_after_test {a b az A B z jump st} (ok : ReadyState s a b az A B z jump st)
    (c : Constants s) (m : BridgeMove) :
    ReadyState (tested s m) a b az A B z jump st ∧ Constants (tested s m) ∧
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

end DCH.Unified.Merger.PosState.SearchProof
