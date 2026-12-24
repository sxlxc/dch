module
public import DCH.Unified.Merger.ColumnRay.GateRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open CertRefine.PerturbBridge (guardPt)
open GateExample

/-- Concrete execution on two guards and two caches. No initial tree rows
or lane assumptions are required. Both cursor registers meet at gateR. -/
theorem gates_nonvacuous :
    [west,east].map key = [0,0] ∧
    ∃ t, buildPaddedRoutine.Runs GateExample.start t 123 GateExample.start.size ∧
      t.heap = GateExample.start.heap ∧ Padded t [west,east] 0 ∅ ∧
      ∃ y, releasePaddedRoutine.Runs t y (C_col_free*3) t.size ∧ y.heap = GateExample.start.heap := by
  obtain ⟨s,go,hs,eq,slots⟩ := prepared
  let u := ((((((low s).put 0 .nil).put 24 .nil).put 25 .nil).put 26 (.scalar 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (Splitter.buildInit.toRoutine 27).Runs (low s) u 11 s.size :=
    (Step.sound _ _ (by simp [Splitter.buildInit,Step.seqList,Step.exec,u])).1
  have stop : u.reg 31 = u.reg 30 := by simp +decide [u,Store.put,eq]
  have done : collect.Runs u u 1 u.size := whileNeq_done stop
  obtain ⟨t,run,out,keep⟩ := embed_runs (s:=s) (Routine.seq_runs 27 init done)
  have hp : t.heap = GateExample.start.heap := (congrArg Store.heap out).trans hs
  have bank : bankRegs t = bankRegs s := funext fun _ => congrFun keep _
  have model : Padded t [west,east] 0 ∅ := by
    refine ⟨⟨none,some west,none,some east⟩,[],⟨rfl,?_,by simp,?_,by decide,by decide,.nil⟩,
      by rw [bank];exact slots,?_⟩
    · norm_num [Slots.left,West,pad,west,guardPt,boundaryIdx]
    · norm_num [Slots.right,East,pad,east,guardPt,boundaryIdx]
    rw [out];simp +decide [u,Store.put]
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨rfl,_,(Routine.seq_runs (port 27) go run).mono le_rfl ?_,hp,model,?_⟩
  · change max GateExample.start.size (max s.size s.size) ≤ _
    rw [max_self];exact max_le le_rfl go.output_size
  exact releasePaddedRoutine_runs model (by simpa using hp) (fun _ m => (Finmap.notMem_empty m).elim)

end DCH.Unified.Merger.ColumnRay
