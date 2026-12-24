module

public import DCH.Unified.Merger.PosState.Move
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState.SearchProof
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical
open PointerBridgeSearch
open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

structure ReadyState (s : Mem) (a b : ℕ → ℕ) (az : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses) (st : SearchPosition) : Prop where
  left : AtWindow s false a A.length st.left
  right : AtWindow s true b B.length st.right
  sep : s.reg 2 = .ptr az
  rowsA : Readable s.heap a A (jump false)
  rowsB : Readable s.heap b B (jump true)
  rowsZ : SymSepRow s.heap az z

variable {s t : Mem} {a b : ℕ → ℕ} {az : ℕ} {A B : SymSearchChain}
    {z : SymSep} {jump : Bypasses} {st : SearchPosition} {side d : Bool}

theorem linked_dispatch_runs {gi gj : ℕ} (oa : OrderedX A) (ob : OrderedX B)
    (target : SymBridgeTarget A B z gi gj) (valid : st.Valid A.length B.length gi gj)
    (ok : ReadyState s a b az A B z jump st) (c : Constants s)
    (out : s.reg 3 = .scalar (moveCode (oracle A B z st)))
    (step : (oracle A B z st).step = some (side,d)) :
    ∃ t, Run dispatch s t (moveClock+3) s.size ∧ t.heap = s.heap ∧
      ReadyState t a b az A B z jump (st.move side d jump) ∧ Constants t := by
  obtain ⟨li,lg,lm,ri,rg,rn⟩ := valid
  have dir := target _ (li.2.trans_le lm) _ (ri.2.trans_le rn) side d step
  cases side
  · obtain ⟨t,run,heap,pos,save⟩ := linked_ptrMove_runs ok.rowsA oa ok.left d li lm lg dir c.nil c.lt
    exact ⟨t,dispatch_run c out step run,heap,
      ⟨pos,save.other ok.right,(save 2 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ok.sep,heap.symm ▸ ok.rowsA,heap.symm ▸ ok.rowsB,
        heap.symm ▸ ok.rowsZ⟩,save.constants c⟩
  · obtain ⟨t,run,heap,pos,save⟩ := linked_ptrMove_runs ok.rowsB ob ok.right d ri rn rg dir c.nil c.lt
    exact ⟨t,dispatch_run c out step run,heap,
      ⟨save.other ok.left,pos,(save 2 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ok.sep,heap.symm ▸ ok.rowsA,heap.symm ▸ ok.rowsB,
        heap.symm ▸ ok.rowsZ⟩,save.constants c⟩

end DCH.Unified.Merger.PosState.SearchProof
