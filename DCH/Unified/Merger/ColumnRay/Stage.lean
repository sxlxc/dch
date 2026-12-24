module
public import DCH.Unified.Merger.ColumnRay.BothAt
public import DCH.Unified.Merger.ColumnRay.PaddedVertical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def stageRays : Step R_tp 10 :=
  .seq (.copy (port 16) (high 12)) (.copy (port 17) (high 13))

theorem stageRays_runs {s : StoreCol} {v : Window} {l r : Rows} {q z : ℕ}
    (pair : Pair s v l r q z) (a : (low s).reg 16 = .ptr v.l.addr)
    (b : (low s).reg 17 = .ptr v.r.addr) :
    ∃ t, (stageRays.toRoutine (port 27)).Runs s t 3 s.size ∧ t.heap = s.heap ∧ Pair t v l r q z ∧
      bankRegs t 10 = bankRegs s 10 ∧ bankRegs t 11 = bankRegs s 11 ∧
      bankRegs t 12 = .ptr v.l.addr ∧ bankRegs t 13 = .ptr v.r.addr := by
  let t := (s.put (high 12) (.ptr v.l.addr)).put (high 13) (.ptr v.r.addr)
  rw [Fusion.reg_low] at a b
  have ex : stageRays.exec s = some t := by
    simp [stageRays,Step.exec,t,Store.put,high,Fusion.separate,a,b]
  have keep (i : Fin 32) (hi : i ≠ 12) (hj : i ≠ 13) : bankRegs t i = bankRegs s i := by
    change t.reg (high i) = s.reg (high i)
    simp [t,Store.put,high_ne hi,high_ne hj]
  refine ⟨_,(Step.sound _ _ ex).1,rfl,?_,keep 10 (by decide) (by decide),
    keep 11 (by decide) (by decide),?_,?_⟩
  · unfold Pair;simp (disch := decide) only [keep];exact pair
  · change t.reg (high 12) = _
    simp [t,Store.put,high_ne (i:=12) (j:=13) (by decide)]
  exact Function.update_self _ _ _

end DCH.Unified.Merger.ColumnRay.Exact
