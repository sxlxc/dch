module
public import DCH.Unified.Merger.PhysMergerFinal.Table
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

namespace Probe

def inspect (b : Bool) : Routine TableWidth 10 :=
  .seq (Fin.castAdd Count answer) ((copyPivot.bank R_tp).bank Count)
    (.seq (Fin.castAdd Count answer) (table b) ((freePivotCopy.bank R_tp).bank Count))

def total (k : ℕ) := 7 + 1 + (bill k + 1 + 1)
def completeRate (r : ℕ) := total r

private theorem total_le (r n : ℕ) : total (r*(1+n)) ≤ completeRate r * (1+n) := by
  unfold completeRate total bill slotCost baseCost
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,←Nat.mul_assoc]
  omega

theorem inspect_runs (a : Enclosed w t) (slot : Fin 1 → Word) (bank : Fin R_tp → Word)
    (vals : Fin Count → Word) :
    let initial := (((record t w.a.pivot).extend slot).extend bank).extend vals
    let work := completeRate rate * (1+xs.length)
    ∃ y, (inspect b).Runs initial y work (t.size+1) ∧ SweepAudit (inspect b) initial y work (t.size+1) ∧
      y.base.base.base = record t w.a.pivot ∧ Reading w y := by
  intro initial work
  have one := copyPivot_runs t w.a.pivot (slot 0)
  rw [show (fun _ : Fin 1 => slot 0) = slot by funext j; fin_cases j; rfl] at one
  have start := (copyPivot.bank R_tp).bank_runs vals (copyPivot.bank_runs bank one)
  obtain ⟨u,go,base,readings⟩ := table_runs a bank vals
  rw [copied_size] at go
  have done := (freePivotCopy.bank R_tp).bank_runs u.extra
    (freePivotCopy.bank_runs u.base.extra (copied_free_runs t w.a.pivot))
  have src : ((copied t w.a.pivot).extend u.base.extra).extend u.extra = u := by
    change u.base.base = _ at base
    rw [←base,Store.extend_base,Store.extend_base]
  rw [src] at done
  let y := (((record t w.a.pivot).extend (fun _ : Fin 1 => Word.ptr (copyAddr t))).extend
    u.base.extra).extend u.extra
  have goAll : (inspect b).Runs initial y work (t.size+1) :=
    (Routine.seq_runs _ start (Routine.seq_runs _ go done)).mono
      (total_le rate xs.length) (max_le le_rfl (max_le le_rfl le_rfl))
  refine ⟨y,goAll,sweep_audit goAll,?_,read ?_⟩
  · simp only [y,Store.base_extend]
  intro i
  simpa only [y,Store.extra,Store.extend,Fin.addCases_right] using readings i

end Probe
end DCH.Unified.Merger.PhysMergerFinal.Start
