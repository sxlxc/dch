module

public import DCH.Hull.ChartSlotCompanionReserved
import Mathlib.Tactic

/-! Keep the companion stack in place across calls and restore the payloads only once. -/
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

structure Hold (h : Rows 9) (a : Raw R) (s : Wide R) (tm used : ℕ)
    (f : Names) (m : Reserve9.Host R) (H : Rows 11) (z : ℕ) (xs : Links) : Prop where
  raw : Reserved h a m tm used
  represented : Embeds f ∅ m.heap H
  layout : View H (HeapFrame.row f m.reg) s z xs
  held : ∀i∈h.keys,f i=i
  len : xs.length≤used
  live : Opened s.heap s.reg

theorem Hold.old (hold : Hold h a s tm used f m H z xs) : h.keys⊆s.heap.keys := by
  intro i hi
  have mem := hold.layout.data.sub (hold.represented.member (hold.raw.existing hi))
  rwa [hold.held _ hi] at mem

def firstPart (P : Code R) : Code (R+10) :=
  .seq (head (R+4)) (setup (R+4)) (program (Reserve9.call P))
def nextPart (P : Code R) : Code (R+10) :=
  program (Reserve9.program P)
def lastPart (P : Code R) : Code (R+10) :=
  .seq (head (R+4)) (nextPart P) (cleanup (R+4))

theorem first_growing (P : Code R) : RecordFields.Growing (firstPart P) :=
  ((growing_allocate _).seq (RecordFields.script_effect true _ _) _).seq (growing_program _) _
theorem last_growing (P : Code R) : RecordFields.Growing (lastPart P) :=
  (growing_program _).seq (growing_cleanup _) _


theorem first_runs (ok : Opened s.heap s.reg) (go : P.Runs (input s) a time peak) :
    ∃u used f m H z xs,(firstPart P).Runs s u (27*used+7) (s.size+1+used) ∧
      Hold s.heap a u time used f m H z xs := by
  obtain ⟨m,used,main,raw⟩ := reserve_first ok go
  obtain ⟨init,begin_⟩ := setup_runs ok
  obtain ⟨u,f,H,xs,done_,out,rep,held,len⟩ :=
    run (Reserve9.growing_call P) main begin_ (sealed ok)
  have sz := init.output_size
  have full : (firstPart P).Runs s u (27*used+7) (s.size+1+used) :=
    (Routine.seq_runs _ init done_).mono (by omega) (by omega)
  exact ⟨u,used,f,m,H,_,xs,full,raw,rep,out,by simpa [source] using held,len,
    opened_out full ok (first_growing P)⟩

theorem next_runs (old : Hold h a s tm used f m H z xs) (go : P.Runs a c time peak) :
    ∃u n t g K ys,(nextPart P).Runs s u (27*t) (s.size+t) ∧
      Hold h c u (tm+time) (used+t) g n K z ys := by
  obtain ⟨n,t,main,raw⟩ := reserve_next old.raw go
  obtain ⟨pc,halt,path⟩ := main
  let B := Reserve9.program P
  have simulated : Sim B (B.state B.first m) s f H z xs :=
    ⟨old.raw.sealed,old.represented,old.layout⟩
  obtain ⟨u,g,K,ys,exec,state,held,len⟩ := trace (Reserve9.growing_program P) path simulated
  have full : (nextPart P).Runs s u (27*t) (s.size+t) := by
    refine ⟨entry B pc,?_,exec⟩
    simp [nextPart,B,entry,body,dispatch,halt]
    rfl
  exact ⟨u,n,t,g,K,ys,full,raw,state.names,state.map,
    fun i hi => (held i (old.raw.existing hi)).trans (old.held _ hi),
    len.trans (Nat.add_le_add_right old.len _),opened_out full old.live (growing_program _)⟩

theorem last_runs (old : Hold h a s tm used f m H z xs) (go : P.Runs a c time peak) :
    ∃u t g,(lastPart P).Runs s u (27*t+16*(used+t)+8) (s.size+t) ∧
      used+t ≤ 44*(tm+time)+9 ∧ (∀i∈h.keys,g i=i) ∧
      (∀i,u.reg (pin i)=HeapFrame.word g (c.reg i)) ∧
      ∀i v,c.heap.lookup i=some v → u.heap.lookup (g i)=some (HeapFrame.row g v) := by
  obtain ⟨u,n,t,g,K,ys,main,next⟩ := next_runs old go
  obtain ⟨v,done_,ports,rows⟩ := cleanup_runs next.layout
  have sz := main.output_size
  have len := next.len
  obtain ⟨b,view⟩ := next.raw.current
  refine ⟨v,t,g,(Routine.seq_runs _ main done_).mono (by omega) (by omega),
    next.raw.paid,next.held,?_,?_⟩
  · intro i
    rw [pin,ports,row_apply,view.ports]
  intro i v hit
  obtain ⟨r,rd,eq⟩ := view.shape.data _ _ hit
  rw [←eq]
  exact rows _ _ (next.represented.localRow _ _ rd)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
