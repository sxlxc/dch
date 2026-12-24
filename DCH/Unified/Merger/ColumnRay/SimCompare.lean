module
public import DCH.Unified.Merger.ColumnRay.SimBranch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {a b : Step R 10} {i j : Fin R}

def compareStep (rev : Bool) (i j : Fin R) (a b : Step R 10) : Step R 10 :=
  .seq (.read i lowField j) (if rev then .ifLt j rKey b a else .ifLt rKey j a b)

theorem simulateCmp (rev : Bool) (hi : i ≠ rKey) (hj : j ≠ rKey)
    (ha : Sim a) (hb : Sim b) : Sim (compareStep rev i j a b) := by
  intro wall
  obtain ⟨A,m,one⟩ := ha wall
  obtain ⟨B,n,two⟩ := hb wall
  refine ⟨.seq (port 27) (examine wall i j) (ifEq (port 14) (port 15) A B),
    cmpFee wall+6+1+(max m n+1),?_⟩
  intro o f x q s y oracle args heap ex
  cases e : s.reg (cell i) <;> simp [compareStep,Step.exec,image_get hi,e] at ex
  rename_i idx
  cases lk : o.lookup idx <;> simp [lk] at ex
  rename_i row
  have scalar : ∃ k, row lowField = .scalar k := by
    cases val : row lowField <;> cases rev <;>
      simp [Step.exec,Store.put,image_key,Ne.symm hj,val] at ex ⊢
  obtain ⟨k,val⟩ := scalar
  obtain ⟨u,run,hu,ku,im,flag⟩ := examine_runs oracle args heap hj e lk val
  obtain ⟨_,_,_,_,ne⟩ := oracle.answer _ _ _ lk val
  have branch : (if x < k then a else b).exec ⟨image x u,o⟩ = some y := by
    rw [im]
    cases rev <;> rcases ne.lt_or_gt with lt|lt <;>
      simp [Step.exec,Store.put,Ne.symm hj,image_key,val,lt,lt.not_gt] at ex ⊢ <;> exact ex
  have ready := Query.keep args ku
  by_cases h : x < k
  · rw [ite_eq_left h] at branch
    obtain ⟨t,call,ht,kt,out⟩ := one oracle ready (hu.trans heap) branch
    have go := ifEq_true (Q:=B) (flag.mpr h) call
    exact ⟨_,(Routine.seq_runs _ run go).mono (by omega) (by simp [Store.size,hu]),
      ht.trans hu,kt.trans ku,out⟩
  rw [ite_eq_right h] at branch
  obtain ⟨t,call,ht,kt,out⟩ := two oracle ready (hu.trans heap) branch
  have go := ifEq_false (P:=A) (mt flag.mp h) call
  exact ⟨_,(Routine.seq_runs _ run go).mono (by omega) (by simp [Store.size,hu]),
    ht.trans hu,kt.trans ku,out⟩

theorem Sim.lt (hi : i ≠ rKey) (hj : j ≠ rKey) (ha : Sim a) (hb : Sim b) :
    Sim (.seq (.read i lowField j) (.ifLt rKey j a b)) := simulateCmp false hi hj ha hb
theorem Sim.gt (hi : i ≠ rKey) (hj : j ≠ rKey) (ha : Sim a) (hb : Sim b) :
    Sim (.seq (.read i lowField j) (.ifLt j rKey a b)) := simulateCmp true hi hj hb ha

end DCH.Unified.Merger.ColumnRay.Exact
