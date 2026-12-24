module
public import DCH.Unified.Merger.TwoPhaseEngine.Route
import DCH.Machine.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open SideQueue Opening DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

def NullTable (table : ℕ → Cursor.Ends) := ∀ n, table n = ⟨.nil,.nil,.nil,.nil⟩

theorem opening_slot_after (n) (i : Fin 4) : CertRefine.Color.R + 35 ≤ (Opening.slot n i).val := by
  change _ ≤ CertRefine.Color.R + 35 + 4 * min n 31 + i.val
  omega

theorem opening_slots_high : 124 ≤ CertRefine.Color.R + 35 := by
  unfold CertRefine.Color.R SymbolicApply.MarkRegs predRegs Perturb.Fixed.file
    Perturb.Sparse.Physical.ScalarBank.registers Perturb.Sparse.Physical.ScalarBank.extra
    Perturb.Sparse.Physical.width
  omega

theorem activate_runs_preserving_extra {s : Opening.Mem} {zs : List SiteData}
    (heads : ∀ b, s.reg (win (SideQueue.head b)) = front ((side zs b).map SiteData.addr)) (d : Bool) :
    ∃ t, (activate d).Runs s t 33 s.size ∧ t.heap = s.heap ∧ Active s t zs d ∧
      ∀ i : Fin R_win, CertRefine.Color.R + 35 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨t,run,hp,ready⟩ := activate_runs heads d
  refine ⟨t,run,hp,ready,?_⟩
  intro i hi
  have off (j : Fin R_win) (hj : j.val < CertRefine.Color.R + 35) : i ≠ j :=
    fun eq => hj.not_ge (eq ▸ hi)
  have low (j : Fin 124) : i ≠ win j := fun eq =>
    j.isLt.not_ge (show 124 ≤ (win j).val from eq ▸ opening_slots_high.trans hi)
  have cell (j : Fin 35) : i ≠ Handoff.cell j := off _ (Nat.add_lt_add_left j.isLt _)
  have ev := (show ∃ v, (activateStep d).exec s = some v from by
    obtain ⟨v,ev,_,_⟩ := Handoff.init_exec s
    exact ⟨_,by rw [activateStep,Step.exec,ev];rfl⟩)
  obtain ⟨v,go⟩ := ev
  have eq : t = v := by
    obtain ⟨x,left,one,_⟩ := run.call
    obtain ⟨y,right,two,_⟩ := (Step.sound (activateStep d) (win 8) go).1.call
    exact left.symm.trans ((congrArg (activate d).memory (one.unique two).1).trans right)
  rw [eq]
  simp only [activateStep,Handoff.init,Step.seqList,Step.exec,Option.bind_some,Option.some.injEq] at go
  rw [←go]
  simp only [Store.put,Function.update_of_ne (low _),Function.update_of_ne (cell _)]

end DCH.Unified.Merger.TwoPhaseEngine
