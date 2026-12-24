module

public import DCH.Hull.ChartSlotCompanionHigh
import Mathlib.Tactic

/-! Only six scratch registers are needed beyond the source register bank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

abbrev Scratch (R : ℕ) := Fin (R+6)
def port (i : Fin R) : Scratch R := Fin.castAdd 6 i
def localReg (R : ℕ) (i : Fin 6) := Fin.natAdd R i
def head (R : ℕ) := localReg R 0
def tag (R : ℕ) := localReg R 1
def temp (R : ℕ) := localReg R 2
def copyTo (R : ℕ) := localReg R 3
def spare (R : ℕ) := localReg R 4
def null (R : ℕ) := localReg R 5
abbrev Ops (R : ℕ) := Script (R+6) 9
abbrev Call (R : ℕ) := Routine (R+6) 9

@[simp] theorem port_off (i : Fin R) (j : Fin 6) : port i≠localReg R j := by
  intro h;have := congrArg Fin.val h;simp [port,localReg] at this;omega
@[simp] theorem off_port (i : Fin R) (j : Fin 6) : localReg R j≠port i := (port_off i j).symm

structure Frame (H : Rows 11) (s : Machine R) (z : ℕ) (xs : Links) : Prop where
  data : Layout H s.heap z (s.reg (head R)) xs
  stamp : s.reg (tag R)=.ptr z
  zero : s.reg (null R)=.nil

structure View (H : Rows 11) (reg : Fin R → Word) (s : Machine R) (z : ℕ) (xs : Links)
     : Prop extends Frame H s z xs where
  ports : ∀i,s.reg (port i)=reg i


variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

theorem View.put (ok : View H reg s z xs) (r : Fin R) (value : Word) :
    View H (Function.update reg r value) (s.put (port r) value) z xs := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simpa [Store.put,head] using ok.data
  · simpa [Store.put,tag] using ok.stamp
  · simpa [Store.put,null] using ok.zero
  intro i
  by_cases eq : i=r
  · subst i;simp [Store.put]
  simp [Store.put,ok.ports,eq,
    show port i≠port r by simp [port,eq]]

theorem View.work (ok : View H reg s z xs) {j : Fin 6}
    (h : j≠0) (t : j≠1) (n : j≠5) (value : Word) :
    View H reg (s.put (localReg R j) value) z xs := by
  have miss (i : Fin 6) (ne : j≠i) : localReg R i≠localReg R j :=
    fun eq => ne.symm (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  refine ⟨⟨?_,?_,?_⟩,fun i => (Function.update_of_ne (port_off i j) ..).trans (ok.ports i)⟩
  · simpa only [Store.put,head,Function.update_of_ne (miss 0 h)] using ok.data
  · simpa only [Store.put,tag,Function.update_of_ne (miss 1 t)] using ok.stamp
  · simpa only [Store.put,null,Function.update_of_ne (miss 5 n)] using ok.zero

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
