module

public import DCH.Unified.Merger.PointerBridgeSearch.Loop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

theorem ptrBridgeSearchRoutine_runs
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (s : Store PtrRegs 10)
    (hA : PtrChainStored s.heap addrA A (jump false))
    (hB : PtrChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    (oa : OrderedX A) (ob : OrderedX B)
    {gi gj : ℕ} (htarget : SymBridgeTarget A B z gi gj)
    {fuel : ℕ} {st : SearchPosition} {r : SearchResult}
    (hval : st.Valid A.length B.length gi gj)
    (hloop : symBridgeLoop A B z jump fuel st = some r)
    (hU : s.reg rU = .ptr (addrA st.left.atIndex))
    (hV : s.reg rV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg rZ = .ptr addrZ)
    (hULo : s.reg rULo = (PtrWindow.ofWindow addrA A.length st.left).loPtr)
    (hUHi : s.reg rUHi = (PtrWindow.ofWindow addrA A.length st.left).hiPtr)
    (hVLo : s.reg rVLo = (PtrWindow.ofWindow addrB B.length st.right).loPtr)
    (hVHi : s.reg rVHi = (PtrWindow.ofWindow addrB B.length st.right).hiPtr) :
    ∃ t, ptrBridgeSearchRoutine.Runs s t (ptrSearchStepClock * r.tests + ptrSearchInitClock) s.size ∧
      t.heap = s.heap ∧
      t.reg rU = .ptr (addrA r.final.left.atIndex) ∧
      t.reg rV = .ptr (addrB r.final.right.atIndex) ∧
      t.reg rZ = .ptr addrZ ∧
      t.reg rOut = .scalar 0 := by
  let v := s.base (R:=16+K) (K:=DirRegs)
  let u := v.base (R:=16) (K:=K)
  have ok : StateOK u addrA addrB addrZ A B z jump st :=
    ⟨AtWindow.of_ptrs hU hULo hUHi,AtWindow.of_ptrs hV hVLo hVHi,hZptr,hA,hB,hZ⟩
  obtain ⟨w,first,ok',c⟩ := init_runs ok
  have test := oracleCall_runs ok' hval
  obtain ⟨ready,c',out⟩ := after_test ok' c (oracle A B z st)
  obtain ⟨len,t,rest,last,zero,_⟩ := searchLoop_runs oa ob htarget fuel hval ready c' out hloop
  have all := first.then (test.then rest)
  obtain ⟨e,g,run⟩ := all.runs (v.extra (R:=16) (K:=K)) (s.extra (R:=16+K) (K:=DirRegs))
  have start : packed u v.extra s.extra = s := by
    unfold packed u
    rw [Store.extend_base]
    exact Store.extend_base s
  rw [start] at run
  refine ⟨packed t e g,run.mono ?_ le_rfl,all.heap,?_,?_,?_,?_⟩
  · rw [len,Nat.mul_succ]
    unfold ptrSearchStepClock ptrSearchInitClock
    omega
  · exact (packed_port ..).trans last.left.ptr
  · exact (packed_port ..).trans last.right.ptr
  · exact (packed_port ..).trans last.sep
  · exact (packed_port ..).trans zero

end DCH.Unified.Merger.PointerBridgeSearch
end
