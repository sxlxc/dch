module

public import DCH.Unified.Merger.TaggedBridgeSearch.Oracle
import all DCH.Unified.Merger.PointerBridgeSearch.Loop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open PerturbCmp (activePool decidePred polyCmpX predClock)
open CertRefine MergerInit.Machine
variable {ta tb : ℕ → Word}
variable {s t : Mem} {a b : ℕ → ℕ} {az : ℕ} {A B : SymSearchChain}
    {z : SymSep} {jump : Bypasses} {st : SearchPosition} {gi gj : ℕ}

theorem init_tagged_runs (ok : TaggedState ta tb s a b az A B z jump st) :
    ∃ t, Exec (init.bank DirRegs) s t 11 ∧ TaggedState ta tb t a b az A B z jump st ∧ Constants t := by
  let s₁ := s.put 8 (.scalar (-1))
  let s₂ := s₁.put 9 .nil
  let s₃ := s₂.put 10 (.scalar 0)
  let s₄ := s₃.put 11 (.scalar 1)
  let s₅ := s₄.put 12 (.scalar 2)
  let u := s₅.put 13 (.scalar 3)
  have run := (bank (rConst_runs s (-1) 8)).then ((bank (rClear_runs s₁ 9)).then
    ((bank (rConst_runs s₂ 0 10)).then ((bank (rConst_runs s₃ 1 11)).then
      ((bank (rConst_runs s₄ 2 12)).then (bank (rConst_runs s₅ 3 13))))))
  change Run init s u 11 (max s.size (max s.size (max s.size (max s.size (max s.size s.size))))) at run
  simp only [max_self] at run
  have save (i : R) (hi : i.val < 8) : u.reg i = s.reg i := by
    have ne (j : R) (hj : 8 ≤ j.val) : i ≠ j := by intro e; subst i; omega
    simp [u,s₅,s₄,s₃,s₂,s₁,Store.put,ne 8 (by decide),ne 9 (by decide),ne 10 (by decide),
      ne 11 (by decide),ne 12 (by decide),ne 13 (by decide)]
  refine ⟨u,Exec.ofRun run rfl,⟨⟨(save _ (by decide)).trans ok.left.ptr,fun d =>
    (save _ (by cases d <;> decide)).trans (ok.left.limits d)⟩,
    ⟨(save _ (by decide)).trans ok.right.ptr,fun d =>
    (save _ (by cases d <;> decide)).trans (ok.right.limits d)⟩,
    (save _ (by decide)).trans ok.sep,ok.rowsA,ok.rowsB,ok.rowsZ⟩,?_⟩
  constructor <;> simp +decide [u,s₅,s₄,s₃,s₂,s₁,Store.put,value,Perturb.Sparse.Physical.encode]

theorem searchLoop_tagged_runs (oa : OrderedX A) (ob : OrderedX B) (target : SymBridgeTarget A B z gi gj)
    (fuel : ℕ) {r : SearchResult} (valid : st.Valid A.length B.length gi gj)
    (ok : TaggedState ta tb s a b az A B z jump st) (c : Constants s)
    (out : s.reg 3 = .scalar (moveCode (oracle A B z st)))
    (loop : symBridgeLoop A B z jump fuel st = some r) :
    r.tests = r.departures.length + 1 ∧
    ∃ t, Exec searchLoop s t (ptrSearchStepClock * r.departures.length + 1) ∧
      TaggedState ta tb t a b az A B z jump r.final ∧ t.reg 3 = .scalar 0 := by
  induction fuel generalizing s st r with
  | zero => simp [symBridgeLoop] at loop
  | succ fuel ih =>
    rw [symBridgeLoop] at loop
    generalize hm : directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z = m at loop
    change oracle A B z st = m at hm
    rw [hm] at out
    cases step : m.step with
    | none =>
      rw [step] at loop
      obtain rfl := Option.some.inj loop
      have found : m = .found := by cases m <;> simp_all only [BridgeMove.step,reduceCtorEq]
      rw [found] at out
      exact ⟨rfl,s,loop_done (out.trans c.zero.symm),ok,out⟩
    | some pair =>
      obtain ⟨side,d⟩ := pair
      rw [step] at loop
      cases rec : symBridgeLoop A B z jump fuel (st.move side d jump) with
      | none => simp [rec] at loop
      | some r' =>
        simp [rec] at loop
        obtain rfl := loop
        have ne : s.reg 3 ≠ s.reg 10 := by
          rw [out,c.zero]
          cases m <;> simp [BridgeMove.step,moveCode] at step ⊢
        rw [← hm] at out step
        have dir := target _ (valid.1.2.trans_le valid.2.2.1)
          _ (valid.2.2.2.1.2.trans_le valid.2.2.2.2.2) side d step
        have next := (st.move_spec valid side d jump dir).1
        obtain ⟨u,run,heap,ok',c'⟩ := dispatch_tagged_runs oa ob target valid ok c out step
        have test := oracleCall_tagged_runs ok' next
        obtain ⟨ok'',c'',out''⟩ := after_tagged_test ok' c' (oracle A B z (st.move side d jump))
        obtain ⟨len,t,rest,endState,zero⟩ := ih next ok'' c'' out'' rec
        have one := (Exec.ofRun run heap).then test
        have all := loop_more ne one rest
        refine ⟨by simp [len],t,?_,endState,zero⟩
        simp only [List.length_cons,Nat.mul_succ]
        rw [Nat.add_comm (ptrSearchStepClock * _) ptrSearchStepClock,Nat.add_assoc]
        exact all

end DCH.Unified.Merger.TaggedBridgeSearch
