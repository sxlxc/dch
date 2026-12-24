module

public import DCH.Hull.ChartSlotCompanionPacked
import Mathlib.Tactic

/-! Keep the reserved marker and all issued physical addresses between public calls. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open Reserve (Sealed high)
open Protection (Guard data)
variable {tm time peak used quota : ℕ} {a c : Raw R} {s u : Wide R}
  {m n : Reserve9.Host R} {P : Code R} {f g : Names}

theorem keys_grow {R F : ℕ} {P : Routine R F} {x y : Store R F}
    (grow : RecordFields.Growing P) (run : P.Runs x y time peak) : x.heap.keys⊆y.heap.keys := by
  have one {v w : P.machine.State} (ev : P.machine.step v=some w) :
      v.heap.keys⊆w.heap.keys := by
    have ok := grow v.pc
    cases op : P.code v.pc with
    | halt => simp [PointerMachine.step,Routine.machine,op] at ev
    | release i j => simp [RecordFields.Allowed,op] at ok
    | alloc i j =>
      simp [PointerMachine.step,Routine.machine,op] at ev;subst w
      exact fun _ hi => Finmap.mem_insert.mpr (.inr hi)
    | clear _ _ | copy _ _ _ | constant _ _ _ | equal _ _ _ _ =>
      simp [PointerMachine.step,Routine.machine,op] at ev;subst w
      exact Finset.Subset.refl _
    | arithmetic _ i j _ _ | less i j _ _ =>
      cases x : v.reg i <;> cases y : v.reg j <;>
        simp [PointerMachine.step,Routine.machine,op,x,y] at ev
      subst w
      exact Finset.Subset.refl _
    | read p _ _ _ | write p _ _ _ =>
      cases arg : v.reg p <;> simp [PointerMachine.step,Routine.machine,op,arg] at ev
      rename_i i
      cases rd : v.heap.lookup i <;> simp [rd] at ev
      subst w
      first | exact Finset.Subset.refl _ | exact fun _ hi => Finmap.mem_insert.mpr (.inr hi)
  have trans {v w : P.machine.State} {t b} (path : Trace P.machine v w t b) :
      v.heap.keys⊆w.heap.keys := by
    induction path with
    | refl => exact Finset.Subset.refl _
    | step ev _ ih => exact (one ev).trans ih
    | weaken _ _ _ ih => exact ih
  obtain ⟨_,_,go⟩ := run
  exact trans go

theorem guard_out (go : P.Runs a c time peak) (ok : Guard {z} a) : Guard {z} c := by
  have trans {v w : P.machine.State} {t b} (path : Trace P.machine v w t b) :
      Guard {z} (data v) → Guard {z} (data w) := by
    induction path with
    | refl => exact id
    | step ev _ ih => exact fun cur => ih (Protection.step cur ev).1
    | weaken _ _ _ ih => exact ih
  obtain ⟨_,_,run⟩ := go
  exact trans run ok

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
