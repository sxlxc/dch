module

public import DCH.Unified.Merger.PointerBridgeSearch.Move
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

structure Constants (s : Mem) : Prop where
  lt : s.reg 8 = value .lt
  nil : s.reg 9 = .nil
  zero : s.reg 10 = .scalar 0
  one : s.reg 11 = .scalar 1
  two : s.reg 12 = .scalar 2
  three : s.reg 13 = .scalar 3

structure StateOK (s : Mem) (a b : ℕ → ℕ) (az : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses) (st : SearchPosition) : Prop where
  left : AtWindow s false a A.length st.left
  right : AtWindow s true b B.length st.right
  sep : s.reg 2 = .ptr az
  rowsA : PtrChainStored s.heap a A (jump false)
  rowsB : PtrChainStored s.heap b B (jump true)
  rowsZ : SymSepRow s.heap az z

def dispatch : Code :=
  branch 3 11 (ptrMove false false)
    (branch 3 12 (ptrMove false true)
      (branch 3 13 (ptrMove true false) (ptrMove true true)))

variable {s t : Mem} {a b : ℕ → ℕ} {az : ℕ} {A B : SymSearchChain}
    {z : SymSep} {jump : Bypasses} {st : SearchPosition} {side d : Bool}

theorem Preserved.constants (save : Preserved s t side) (c : Constants s) : Constants t := by
  have eq (r : R) (hr : 8 ≤ r.val ∧ r.val ≤ 13) : t.reg r = s.reg r := by
    apply save <;> intro e <;> subst r <;> cases side <;> revert hr <;> decide
  exact ⟨(eq 8 (by decide)).trans c.lt, (eq 9 (by decide)).trans c.nil,
    (eq 10 (by decide)).trans c.zero, (eq 11 (by decide)).trans c.one,
    (eq 12 (by decide)).trans c.two, (eq 13 (by decide)).trans c.three⟩

theorem Preserved.other {n w} (save : Preserved s t side)
    (pos : AtWindow s (!side) a n w) : AtWindow t (!side) a n w := by
  constructor
  · exact (save _ (by cases side <;> decide) (by cases side <;> decide)
      (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)).trans pos.ptr
  · intro f
    refine Eq.trans (save _ ?_ ?_ ?_ ?_ ?_) (pos.limits f) <;> cases side <;> cases f <;> decide

theorem dispatch_run {m : BridgeMove} (c : Constants s) (out : s.reg 3 = .scalar (moveCode m))
    (step : m.step = some (side,d)) (go : Run (ptrMove side d) s t moveClock s.size) :
    Run dispatch s t (moveClock+3) s.size := by
  cases m <;> simp only [BridgeMove.step,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at step
    <;> obtain ⟨rfl,rfl⟩ := step
  · apply Run.mono (yes _ go) (by omega) le_rfl
    exact out.trans c.one.symm
  · apply Run.mono (no _ (yes _ go)) (by omega) le_rfl
    · norm_num [out,c.one,moveCode]
    · exact out.trans c.two.symm
  · apply no _ (no _ (yes _ go))
    · norm_num [out,c.one,moveCode]
    · norm_num [out,c.two,moveCode]
    · exact out.trans c.three.symm
  · apply no _ (no _ (no _ go))
    · norm_num [out,c.one,moveCode]
    · norm_num [out,c.two,moveCode]
    · norm_num [out,c.three,moveCode]

def oracle (A B : SymSearchChain) (z : SymSep) (st : SearchPosition) :=
  directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z

theorem dispatch_runs {gi gj : ℕ} (oa : OrderedX A) (ob : OrderedX B)
    (target : SymBridgeTarget A B z gi gj) (valid : st.Valid A.length B.length gi gj)
    (ok : StateOK s a b az A B z jump st) (c : Constants s)
    (out : s.reg 3 = .scalar (moveCode (oracle A B z st)))
    (step : (oracle A B z st).step = some (side,d)) :
    ∃ t, Run dispatch s t (moveClock+3) s.size ∧ t.heap = s.heap ∧
      StateOK t a b az A B z jump (st.move side d jump) ∧ Constants t := by
  obtain ⟨li,lg,lm,ri,rg,rn⟩ := valid
  have dir := target _ (li.2.trans_le lm) _ (ri.2.trans_le rn) side d step
  cases side
  · obtain ⟨t,run,heap,pos,save⟩ := ptrMove_runs ok.rowsA oa ok.left d li lm lg dir c.nil c.lt
    exact ⟨t,dispatch_run c out step run,heap,
      ⟨pos,save.other ok.right,(save 2 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ok.sep,heap.symm ▸ ok.rowsA,heap.symm ▸ ok.rowsB,
        heap.symm ▸ ok.rowsZ⟩,save.constants c⟩
  · obtain ⟨t,run,heap,pos,save⟩ := ptrMove_runs ok.rowsB ob ok.right d ri rn rg dir c.nil c.lt
    exact ⟨t,dispatch_run c out step run,heap,
      ⟨save.other ok.left,pos,(save 2 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ok.sep,heap.symm ▸ ok.rowsA,heap.symm ▸ ok.rowsB,
        heap.symm ▸ ok.rowsZ⟩,save.constants c⟩

end DCH.Unified.Merger.PointerBridgeSearch
end
