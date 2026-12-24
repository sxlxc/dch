module

public import DCH.Hull.ChartSlotSoloPacked
import Mathlib.Tactic

/-! Preserve rank registers, the charged root occurrence and the pending caller over the packed replacement. Only the three actual argument pointers enter the simulated register bank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (ops)
variable {s : Descent.Machine} {d : JoinDelete.Physical.Directory} {slot node : ℕ}
  {m frame : Rows 6} {mate : ℕ → ℕ}

abbrev small (s : Descent.Machine) : Lift.Host 16 := Store.base (K:=19) s

def setup : Descent.Fragment := ops [
  .assignment (.copy 2 18),.assignment (.copy 5 19),.assignment (.copy 8 20),
  .assignment (.copy 10 21),.assignment (.copy 11 22),.assignment (.copy 12 23),
  .assignment (.copy 13 24),.assignment (.copy 14 26),.assignment (.copy 25 17),
  .assignment (.copy 3 2),.assignment (.copy 4 3),.assignment (.clear 0),
  .assignment (.clear 1),.assignment (.clear 4),.assignment (.clear 5),
  .assignment (.clear 6),.assignment (.clear 7),.assignment (.clear 8),
  .assignment (.clear 10),.assignment (.clear 11),.assignment (.clear 12),
  .assignment (.clear 13),.assignment (.clear 14),.assignment (.clear 15)]

def putArgs (s : Descent.Machine) :=
  let a0 := (((s.put 18 (s.reg 2)).put 19 (s.reg 5)).put 20 (s.reg 8))
  let a3 := (((a0.put 21 (s.reg 10)).put 22 (s.reg 11)).put 23 (s.reg 12))
  let a6 := (((a3.put 24 (s.reg 13)).put 26 (s.reg 14)).put 17 (s.reg 25))
  let a9 := (((a6.put 2 (s.reg 3)).put 3 (s.reg 4)).put 0 .nil)
  let a12 := (((a9.put 1 .nil).put 4 .nil).put 5 .nil)
  let a15 := (((a12.put 6 .nil).put 7 .nil).put 8 .nil)
  let a18 := (((a15.put 10 .nil).put 11 .nil).put 12 .nil)
  (((a18.put 13 .nil).put 14 .nil).put 15 .nil)

def restore : Descent.Fragment := ops [
  .assignment (.copy 17 25),.assignment (.copy 3 4),.assignment (.copy 18 3),
  .assignment (.copy 19 5),.assignment (.copy 20 8),.assignment (.copy 21 10),
  .assignment (.copy 22 11),.assignment (.copy 23 12),.assignment (.copy 24 13),
  .assignment (.copy 26 14)]

def putBack (s : Descent.Machine) :=
  let a0 := (((s.put 25 (s.reg 17)).put 4 (s.reg 3)).put 3 (s.reg 18))
  let a3 := (((a0.put 5 (s.reg 19)).put 8 (s.reg 20)).put 10 (s.reg 21))
  let a6 := (((a3.put 11 (s.reg 22)).put 12 (s.reg 23)).put 13 (s.reg 24))
  (a6.put 14 (s.reg 26))

def call (side : Bool) : Descent.Program :=
  .seq 0 (setup.code 0) (.seq 0 ((Lift.program (replace side)).bank 19) (restore.code 0))

def select : Descent.Program := .branch Descent.isLeft (call false) (call true)

set_option maxRecDepth 4096 in
theorem setup_runs (ready : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (old : q.Ready H) (entry : Entry q d H node slot)
    (arg : s.reg 3=.ptr slot) (top : s.reg 4=.ptr node) (dir : s.reg 9=.ptr q.dir) :
    (setup.code 0).Runs s (putArgs s) 48 s.size ∧
    Lift.Start (small (putArgs s)) m frame H mate ∧
    (small (putArgs s)).reg 2=.ptr slot ∧ (small (putArgs s)).reg 3=.ptr node ∧
    (small (putArgs s)).reg 9=.ptr q.dir := by
  have ev : setup.exec s=some (putArgs s) := rfl
  refine ⟨(setup.sound 0 ev).1,⟨⟨closed,?_⟩,ready.heap,ready.dis,ready.release,ready.packed_,fun _ => rfl⟩,
    arg,top,dir⟩
  have no : Lift.Live H .nil := by simp [Lift.Live]
  have base : Lift.Live H (s.reg 3) := by
    rw [arg];intro i eq;cases eq
    exact entry.here ▸ Merger.Physical.SharedHandle.Retained.read_live
      (entry.names entry.old (List.mem_append_right _ List.mem_cons_self))
  have parent : Lift.Live H (s.reg 4) := by
    rw [top];intro i eq;cases eq;exact Merger.Physical.SharedHandle.Retained.read_live entry.edge
  have address : Lift.Live H (s.reg 9) := by
    rw [dir];intro i eq;cases eq;exact Merger.Physical.SharedHandle.Retained.read_live old.roots.leftHeader
  intro i
  fin_cases i <;> first | exact no | exact base | exact parent | exact address

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
