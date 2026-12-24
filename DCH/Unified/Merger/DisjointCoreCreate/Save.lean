module
public import DCH.Unified.Merger.DisjointCoreCreate.StageRate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Bands

def save : Micro := .seqList [.alloc 4,.write 4 0 9,.write 4 1 10,.write 4 2 11,
  .write 4 3 12,.write 4 4 13,.write 4 5 14,.write 4 6 15]
def load : Micro := .seqList [.read 4 0 9,.read 4 1 10,.read 4 2 11,.read 4 3 12,
  .read 4 4 13,.read 4 5 14,.read 4 6 15,.free 4,.clear 4]

def bundle (m : Mem) : Row :=
  ![m.reg 9,m.reg 10,m.reg 11,m.reg 12,m.reg 13,m.reg 14,m.reg 15,.nil,.nil,.nil]

structure Saved (s t : Bank) (i : ℕ) : Prop where
  fresh : i ∉ s.heap
  heap : t.heap = s.heap.insert i (bundle (small s))
  ptr : slot t 4 = .ptr i
  keep : ∀ j : Port, j.val < 9 → j ≠ 4 → slot t j = slot s j

variable {s t : Bank} {i : ℕ}

theorem Saved.sub (a : Saved s t i) : SymbolicCreate.HeapSub s.heap t.heap := by
  intro j r h
  rw [a.heap,Finmap.lookup_insert_of_ne _ (show j ≠ i from
    fun e => a.fresh (e ▸ Finmap.mem_of_lookup_eq_some h))]
  exact h

theorem Saved.input {I : Inputs} (a : Saved s t i) (inp : InputsAt I s) : InputsAt I t := by
  intro b
  have c := extend (sourceAt inp b) a.sub
  rw [← a.keep (src b) (by cases b <;> decide) (by cases b <;> decide)] at c
  cases b <;> exact c

theorem save_runs (s : Bank) :
    ∃ t i, (inCore (save.toRoutine 8)).Runs s t 15 (s.size+1) ∧ Saved s t i := by
  let m := small s
  let i := m.heap.keys.sup Nat.succ
  let y : Mem := ⟨(m.put 4 (.ptr i)).reg,m.heap.insert i (bundle m)⟩
  have ev : save.exec m = some y := by
    simp +decide [save,Step.seqList,Step.exec,y,i,Store.put]
    congr 1
    funext j;fin_cases j <;> rfl
  obtain ⟨t,go,e⟩ := inCore_runs (s:=s) (Step.sound _ 8 ev).1
  refine ⟨_,i,go,fresh_notMem_heap _,congrArg Store.heap e,?_,?_⟩
  · change (small t).reg 4 = _
    rw [e];simp [y,Store.put]
  intro j hj ne
  let k : Fin 16 := ⟨j.val,by omega⟩
  have nk : k ≠ 4 := fun h => ne (Fin.ext (congrArg (@Fin.val 16) h))
  change (small t).reg k = m.reg k
  rw [e];exact Function.update_of_ne nk ..

end Bands
end DCH.Unified.Merger.DisjointCoreCreate
