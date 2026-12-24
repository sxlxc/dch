module

public import DCH.Hull.ChartEpochTicketReserveGuard
import Mathlib.Tactic

/-! Widen a query which may allocate and release. A temporary high marker
remains live throughout, so no old address can be reallocated and none of
the old rows' auxiliary fields can be cleared. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve.Barrier
open RecordFields Protection HeapFrame FingerTree.Code.Flow
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {D : Finset ℕ} {R F K z k p : ℕ}
variable {M : PointerMachine}

theorem step_below (e : Extra K) {s : M.State} (o : Guard D (data s)) (live : z∈D)
    {i : ℕ} (le : i≤z) : stepExtra s e i=e i := by
  have bound : z<s.fresh := Reserve.lt (h:=s.heap) (o.live live)
  have ne : i≠s.fresh := (lt_of_le_of_lt le bound).ne
  cases op : M.code s.pc <;> simp only [stepExtra,op]
  exact Function.update_of_ne ne ..

theorem walk (e : Extra K) {s t : M.State} (path : Trace M s t k p)
    (ok : Guard D (data s)) (live : z∈D) :
    ∃v,Trace (machine M K) (RecordFields.state e s) (RecordFields.state v t) k p ∧
      ∀i≤z,v i=e i := by
  induction path generalizing e with
  | refl s => exact ⟨e,by simpa [RecordFields.state] using Trace.refl (RecordFields.state e s),by simp⟩
  | step st _ ih =>
    obtain ⟨x,tr,eq⟩ := ih (stepExtra _ e) (Protection.step ok st).1
    exact ⟨x,by simpa [RecordFields.state] using Trace.step (RecordFields.step e st) tr,
      fun i hi => (eq i hi).trans (step_below e ok live hi)⟩
  | weaken _ ht hp ih =>
    obtain ⟨x,tr,eq⟩ := ih e ok
    exact ⟨x,tr.weaken ht hp,eq⟩

theorem protected_run (e : Extra K) (P : Routine R F) {s t : Store R F}
    (ok : Guard D s) (live : z∈D) (run : P.Runs s t k p) (bound : ∀i∈t.heap.keys,i≤z) :
    (routine P K).Runs (store e s) (store e t) k p := by
  obtain ⟨pc,halt,path⟩ := run
  obtain ⟨x,tr,eq⟩ := walk e path ok live
  have same : store x t=store e t := congrArg (PointerMachine.Store.mk t.reg)
    (RecordFields.congr _ (fun i hi => eq i (bound i hi)))
  rw [←same]
  exact ⟨pc,by simp [RecordFields.routine,halt,RecordFields.fields],tr⟩

end DCH.PointerMachine.Reserve.Barrier
