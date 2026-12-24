module

public import DCH.Parametric.BucketAlignment
import Mathlib.Tactic

/-! Read an owner from the actual or canonical list and return its stable
descriptor to the calling bucket program. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode Incidence
open Registry.Native (Directory Lane)
open scoped Classical

def ownerArgs : Code := ops [.assignment (.copy 0 10),.assignment (.clear 13)]
def ownerRead (lane : Lane) : Routine 39 6 := .seq 13 (ownerArgs.code 13)
  (.seq 13 (((Registry.Native.readOwner lane).code 13).bank 25) ((assign (.copy 4 1) : Code).code 13))

theorem ownerRead_runs (s : Mem) {c e l i} (old : Registry.Native.At c e s.heap l)
    (line : Ref.line i∈c.nodes.live) (lane : Lane) (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) :
    ∃t,(ownerRead lane).Runs s t 14 s.size ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧
      t.reg 1=Registry.Native.page c ((lane.get l).owner i) := by
  let a := (s.put 10 (s.reg 0)).put 13 .nil
  have start : ownerArgs.exec s=some a := by simp [ownerArgs,ops,Script.exec,Atom.exec,Assignment.eval,a]
  let low := a.base (K:=25)
  let v := Registry.Native.readState low c lane i ((lane.get l).owner i)
  have op := Registry.Native.owner_exec (s:=low) old lane line ptr rfl
  have call := ((Registry.Native.readOwner lane).code 13).bank_runs (a.extra (K:=25)) (((Registry.Native.readOwner lane).sound 13 op).1)
  rw [Store.extend_base] at call
  let b := v.extend (a.extra (K:=25))
  have done_ : (assign (.copy 4 1) : Code).exec b=some (b.put 1 (b.reg 4)) := by rfl
  have full := Routine.seq_runs 13 (ownerArgs.sound 13 start).1 (Routine.seq_runs 13 call ((assign (.copy 4 1) : Code).sound 13 done_).1)
  exact ⟨_,full.mono (by cases lane <;> decide) (by change max s.size (max s.size s.size)≤_;omega),rfl,rfl,rfl⟩

end DCH.IntervalTree.BucketMemory.Native
