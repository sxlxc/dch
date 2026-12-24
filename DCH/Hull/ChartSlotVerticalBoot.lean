module

public import DCH.Hull.ChartSlotVerticalReady
public import DCH.Hull.ChartSlotDispatch
import Mathlib.Tactic

/-! Clear the inherited scratch words and park the root, parent, child and rank references while the ten-register merger runs. The allocator sees the current arena release pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open Lift (Host Raw Code Start Closed Live)
variable {d : JoinDelete.Physical.Directory} {p : Point} {a slot : ℕ} {side : Bool}

abbrev small (t : Machine) : Host 10 := Store.base (K:=25) t
abbrev raw (s : Machine) (H : Rows 9) := Lift.window (small s) H

def boot : Fragment := ops [.assignment (.copy 11 15),.assignment (.copy 8 16),
  .assignment (.copy 3 17),.assignment (.copy 2 18),.assignment (.copy 5 20),
  .assignment (.copy 10 21),.assignment (.copy 25 11),
  .assignment (.clear 2),.assignment (.clear 3),.assignment (.clear 4),
  .assignment (.clear 5),.assignment (.clear 6),.assignment (.clear 7),.assignment (.clear 8)]

def startAt (s : Machine) :=
  let a := (((s.put 15 (s.reg 11)).put 16 (s.reg 8)).put 17 (s.reg 3)).put 18 (s.reg 2)
  let b := ((a.put 20 (s.reg 5)).put 21 (s.reg 10)).put 11 (s.reg 25)
  let c := (((b.put 2 .nil).put 3 .nil).put 4 .nil).put 5 .nil
  ((c.put 6 .nil).put 7 .nil).put 8 .nil

theorem boot_runs (ok : Ready s H mate m frame) (closed : Lift.Closed H)
    (args : Arguments H d p a slot leaf last side s) :
    (boot.code 0).Runs s (startAt s) 28 s.size ∧
    Start (small (startAt s)) m frame H mate ∧
    (raw (startAt s) H).reg 0=s.reg 0 ∧ (raw (startAt s) H).reg 1=s.reg 1 ∧
    (raw (startAt s) H).reg 9=s.reg 9 := by
  have ev : boot.exec s=some (startAt s) := rfl
  refine ⟨(boot.sound 0 ev).1,⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨loc,dir,b,x,handle,owner,_,_,back,ptr,_⟩ := args.locator
  obtain ⟨row,rd,dd⟩ := Option.map_eq_some_iff.mp back
  have hl : Lift.Live H (s.reg 0) := by
    rw [handle];intro i eq;cases eq;exact Finmap.mem_of_lookup_eq_some rd
  have hd : Lift.Live H (s.reg 9) := by
    rw [owner,←dd];exact closed _ _ rd _
  have nil_ : s.reg 1=.nil := by
    obtain ⟨xs,old,_,points,_⟩ := args.packet.contents
    rw [List.map_eq_nil_iff.mp points] at old;exact old
  have empty : Lift.Live H .nil := by simp [Lift.Live]
  have packet : Lift.Live H (s.reg 1) := nil_.symm ▸ empty
  intro i
  fin_cases i <;> first | exact hl | exact hd | exact packet | exact empty

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
