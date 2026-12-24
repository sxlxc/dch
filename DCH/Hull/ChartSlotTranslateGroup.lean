module

public import DCH.Hull.ChartSlotRename
public import DCH.Hull.ChartGroupNativePerform
import Mathlib.Tactic

/-! The queue preparation and join loop may be translated together.
Both parts only grow the primary heap, so the paired allocator can
maintain its release spine without any untracked allocations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine RecordFields
open scoped Classical

theorem widen_growing {R F : ℕ} {P : Routine R F} (grow : Growing P) (n : ℕ) :
    Growing (routine P n) := by
  intro i
  have ok := grow i
  change Allowed true (RecordFields.fields (Fin.castAdd n) (P.code i))
  cases op : P.code i <;> simp_all [RecordFields.fields,Allowed]

theorem checked_queue : Growing ((routine Group.prepare 3).bank 7) :=
  (widen_growing Group.Native.growing 3).bank 7

theorem checked_perform : Growing Group.Native.perform := by
  have join : Growing Group.Native.invoke :=
    (script_effect true Group.Native.fetch 11).seq
      ((Grove.Prepare.Operand.Index.join_growing.bank 4).seq (script_effect true Group.Native.commit 11) 11) 11
  have run : Growing Group.Native.run := join.loop Group.Native.test 11
  exact (script_effect true Group.Native.loadPorts 11).seq
    (run.seq (script_effect true Group.Native.output 11) 11) 11

def batch : Code 20 := .seq 11 ((routine Group.prepare 3).bank 7) Group.Native.perform

theorem checked_batch : Growing batch := checked_queue.seq checked_perform 11

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
