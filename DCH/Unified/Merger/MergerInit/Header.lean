module

public import DCH.Unified.Merger.MergerInit.Clear
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Header

open FingerTree.Code.Flow

private theorem endpoint {M : PointerMachine} {s t : M.State} {k p : ℕ}
    (tr : Trace M s t k p) (stop : M.step t = none) :
    ∀ {u l q}, Trace M s u l q → M.step u = none → t = u := by
  induction tr with
  | refl =>
    intro u l q go _
    clear ‹M.step u = none›
    induction go with
    | refl => rfl
    | step a => simp [stop] at a
    | weaken _ _ _ ih => exact ih stop
  | weaken _ _ _ ih => exact ih stop
  | @step s v t _ _ a _ ih =>
    intro u l q go end'
    induction go with
    | refl => simp [end'] at a
    | step b tail =>
      obtain rfl := Option.some.inj (a.symm.trans b)
      exact ih stop tail end'
    | weaken _ _ _ rec => exact rec a end'

theorem sameHeap {n : ℕ} {p : Routine n 10} {s t u : Store n 10} {a b c d : ℕ}
    (x : p.Runs s t a b) (y : p.Runs s u c d) : t.heap = u.heap := by
  obtain ⟨i,h,tr⟩ := x
  obtain ⟨j,k,go⟩ := y
  have eq := endpoint tr (by simp [PointerMachine.step,Routine.state,Routine.machine,h]) go
    (by simp [PointerMachine.step,Routine.state,Routine.machine,k])
  exact congrArg (fun v : p.machine.State => v.heap) eq

end Header
end DCH.Unified.Merger.MergerInit
