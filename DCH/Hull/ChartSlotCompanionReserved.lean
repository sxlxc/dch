module

public import DCH.Hull.ChartSlotCompanionGuards
import Mathlib.Tactic

/-! Carry the allocator and its unspent credit across independent calls. -/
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

theorem raw_runs (run : P.Runs a c time peak)
    (old : Reserve9.View z (high a.heap) b a m) (ok : Guard {z} a) :
    ∃ n u t,(Reserve9.program P).Runs m n t (m.size+time) ∧
      Reserve9.View z (high c.heap) u c n ∧
      t+12*high c.heap≤44*time+12*high a.heap := by
  obtain ⟨pc,halt,seq⟩ := run
  obtain ⟨n,u,t,last,fee,go⟩ := Reserve9.trace P seq old ok (Finset.mem_singleton_self _)
  refine ⟨n,u,t,⟨Reserve9.entry P pc,?_,go⟩,last,fee⟩
  simp [Reserve9.entry,Reserve9.body,Reserve9.dispatch,Reserve9.ordinary,
    RecordFields.routine,Routine.bank,halt,RecordFields.fields,Instruction.registers,
    FingerTree.Code.Link.rename]
  rfl

structure Reserved (h : Rows 9) (a : Raw R) (m : Reserve9.Host R)
    (time used : ℕ) : Prop where
  current : ∃b, Reserve9.View (high h) (high a.heap) b a m
  fee : used + 12*high a.heap ≤ 44*time + 12*(high h+1)+9
  safe : Guard {high h} a
  sealed : Sealed ∅ m
  existing : h.keys⊆m.heap.keys

theorem Reserved.paid (ok : Reserved h a m time used) : used≤44*time+9 := by
  obtain ⟨_,start⟩ := ok.current
  have := start.shape.low
  have := ok.fee
  omega

theorem reserve_first (ok : Opened s.heap s.reg) (go : P.Runs (input s) a time peak) :
    ∃m used,(Reserve9.call P).Runs (source s) m used ((source s).size+1+time) ∧
      Reserved s.heap a m time used := by
  rw [←source_eq] at go
  have eq : high (source s).heap=high s.heap := by simp [source,high]
  obtain ⟨pre,init⟩ := Reserve9.start (source s)
  have safe := Reserve9.entry_guard (sealed ok)
  obtain ⟨m,u,t,after,view,paid⟩ := raw_runs go init safe
  have bound := pre.output_size
  have run : (Reserve9.call P).Runs (source s) m (t+9) ((source s).size+1+time) :=
    (Routine.seq_runs _ pre after).mono (by omega) (by omega)
  rw [Reserve9.entry_high,eq] at paid
  have safe' := guard_out go safe
  rw [eq] at safe' view
  refine ⟨m,t+9,run,⟨u,view⟩,by omega,safe',
    (sealed ok).runs (Reserve9.growing_call P) run,?_⟩
  simpa [source] using keys_grow (Reserve9.growing_call P) run

theorem reserve_next (ok : Reserved h a m tm used) (go : P.Runs a c time peak) :
    ∃n t,(Reserve9.program P).Runs m n t (m.size+time) ∧
      Reserved h c n (tm+time) (used+t) := by
  obtain ⟨_,old⟩ := ok.current
  obtain ⟨n,u,t,run,after,paid⟩ := raw_runs go old ok.safe
  have := ok.fee
  exact ⟨n,t,run,⟨u,after⟩,by omega,guard_out go ok.safe,
    ok.sealed.runs (Reserve9.growing_program P) run,
    ok.existing.trans (keys_grow (Reserve9.growing_program P) run)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
