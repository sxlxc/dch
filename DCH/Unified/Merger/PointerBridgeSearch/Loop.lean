module

public import DCH.Unified.Merger.PointerBridgeSearch.Oracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

def init : Code :=
  seq (lift (rConst (-1) 8)) (seq (lift (rClear 9))
    (seq (lift (rConst 0 10)) (seq (lift (rConst 1 11))
      (seq (lift (rConst 2 12)) (lift (rConst 3 13))))))

def body : Program10 := .seq (port 8) (dispatch.bank DirRegs) oracleCall
def searchLoop : Program10 := repeatWhileNeq rOut (port 10) (port 8) body
def ptrBridgeSearchRoutine : Program10 :=
  .seq (port 8) (init.bank DirRegs) (.seq (port 8) oracleCall searchLoop)

def ptrSearchStepClock := moveClock + 3 + 1 + (dirClock + 8) + 2
def ptrSearchInitClock := 14

variable {s t : Mem} {a b : ℕ → ℕ} {az : ℕ} {A B : SymSearchChain}
    {z : SymSep} {jump : Bypasses} {st : SearchPosition} {gi gj : ℕ}

theorem init_runs (ok : StateOK s a b az A B z jump st) :
    ∃ t, Exec (init.bank DirRegs) s t 11 ∧ StateOK t a b az A B z jump st ∧ Constants t := by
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

private theorem loop_done (eq : s.reg 3 = s.reg 10) : Exec searchLoop s s 1 := by
  refine ⟨rfl,fun e g => ⟨e,g,whileNeq_done ?_⟩⟩
  simp [rOut,eq]

private theorem loop_more {u : Mem} {k l : ℕ} (ne : s.reg 3 ≠ s.reg 10)
    (x : Exec body s t k) (y : Exec searchLoop t u l) : Exec searchLoop s u (k+2+l) := by
  refine ⟨y.heap.trans x.heap,fun e g => ?_⟩
  obtain ⟨f,h,one⟩ := x.runs e g
  obtain ⟨v,w,two⟩ := y.runs f h
  have test : (packed s e g).reg rOut ≠ (packed s e g).reg (port 10) := by simpa [rOut] using ne
  have all := whileNeq_step (g:=port 8) test one two
  change Routine.Runs _ _ _ _ (max (max s.size s.size) (max t.size t.size)) at all
  rw [x.size,max_self,max_self] at all
  exact ⟨v,w,all⟩

/-- A proof trace, with no runtime log. Each entry witnesses the two physical
cursors before a dispatch, the selected side and the execution of the body.
The index of this relation is the exact list of symbolic source identities. -/
inductive DepartureTrace (a b : ℕ → ℕ) (az : ℕ) (A B : SymSearchChain)
    (z : SymSep) (jump : Bypasses) :
    Mem → SearchPosition → List (Bool × ℕ) → Mem → SearchPosition → Prop
  | done {s : Mem} {st : SearchPosition} (ok : StateOK s a b az A B z jump st)
      (stop : oracle A B z st = .found) (out : s.reg 3 = .scalar 0) :
      DepartureTrace a b az A B z jump s st [] s st
  | step {s u t : Mem} {st final : SearchPosition} {side d : Bool} {ds : List (Bool × ℕ)}
      (ok : StateOK s a b az A B z jump st)
      (out : s.reg 3 = .scalar (moveCode (oracle A B z st)))
      (dir : (oracle A B z st).step = some (side,d))
      (run : Exec body s u (moveClock + 3 + 1 + (dirClock + 8)))
      (rest : DepartureTrace a b az A B z jump u (st.move side d jump) ds t final) :
      DepartureTrace a b az A B z jump s st (st.source side :: ds) t final

/-- The recursion follows the symbolic departure list, one physical dispatch
and one new oracle call per cons cell. The last oracle result is already zero. -/
theorem searchLoop_runs (oa : OrderedX A) (ob : OrderedX B) (target : SymBridgeTarget A B z gi gj)
    (fuel : ℕ) {r : SearchResult} (valid : st.Valid A.length B.length gi gj)
    (ok : StateOK s a b az A B z jump st) (c : Constants s)
    (out : s.reg 3 = .scalar (moveCode (oracle A B z st)))
    (loop : symBridgeLoop A B z jump fuel st = some r) :
    r.tests = r.departures.length + 1 ∧
    ∃ t, Exec searchLoop s t (ptrSearchStepClock * r.departures.length + 1) ∧
      StateOK t a b az A B z jump r.final ∧ t.reg 3 = .scalar 0 ∧
      DepartureTrace a b az A B z jump s st r.departures t r.final := by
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
      exact ⟨rfl,s,loop_done (out.trans c.zero.symm),ok,out,.done ok (hm.trans found) out⟩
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
        obtain ⟨u,run,heap,ok',c'⟩ := dispatch_runs oa ob target valid ok c out step
        have test := oracleCall_runs ok' next
        obtain ⟨ok'',c'',out''⟩ := after_test ok' c' (oracle A B z (st.move side d jump))
        obtain ⟨len,t,rest,endState,zero,trace⟩ := ih next ok'' c'' out'' rec
        have one := (Exec.ofRun run heap).then test
        have all := loop_more ne one rest
        refine ⟨by simp [len],t,?_,endState,zero,.step ok out step one trace⟩
        simp only [List.length_cons,Nat.mul_succ]
        rw [Nat.add_comm (ptrSearchStepClock * _) ptrSearchStepClock,Nat.add_assoc]
        exact all

end DCH.Unified.Merger.PointerBridgeSearch
end
