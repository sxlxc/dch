module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackResult
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveHead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Fusion Dispatch
open scoped Classical

variable {s u t : State} {z : SiteData} {l r w : Word} {act : Action}
    {sites xs : List SiteData} {spent : ℕ} {b : Phase.Queue}

theorem LocalOutput.quiet (out : LocalOutput s u t z l r w .terminal sites spent)
    (nil : saved u (Emit.source 2) = .nil) : saved t (Emit.source 3) = saved u (Emit.source 3) := by
  cases out with
  | terminal data emit _ _ _ _ head =>
    simp only [head,emit,Emit.submit,Emit.ticket,nil,ite_true,data.head]

theorem Phase.ready_fixed (s : State) (w : Word) (i : Fin R_core) (hi : 10 ≤ i.val) :
    saved (ready s w) i = saved s i := by
  have a : i.val ≠ anchor.val := by change i.val ≠ 0;omega
  have b : i.val ≠ (arg 8).val := by change i.val ≠ 8;omega
  have c : i.val ≠ (arg 9).val := by change i.val ≠ 9;omega
  simp only [ready,reg_saved,Store.put,Function.update_of_ne (slots_ne a),
    Function.update_of_ne (slots_ne b),Function.update_of_ne (slots_ne c)]

theorem Phase.Reach.fixed (seen : Reach s xs t b) (i : Fin R_core)
    (hi : 10 ≤ i.val) (e : i ≠ Emit.source 3) : saved t i = saved s i := by
  have a : i ≠ arg 3 := fun eq => (by decide : ¬10 ≤ (arg 3).val) (eq ▸ hi)
  have k : i ≠ arg 7 := fun eq => (by decide : ¬10 ≤ (arg 7).val) (eq ▸ hi)
  induction seen with
  | base => rfl
  | step _ _ pop out _ ih => rw [out.fixed i a e k,pop.bank,ready_fixed _ _ i hi,ih]

theorem Phase.Reach.zero (seen : Reach s xs t b) (start : saved s (arg 9) = .nil) :
    saved t (arg 9) = .nil := by
  cases seen with
  | base => exact start
  | step _ _ pop out _ =>
    rw [out.fixed _ (by decide) (by decide) (by decide),pop.bank]
    exact Function.update_self ..

end DCH.Unified.Merger.DisjointCoreTwoPhase
