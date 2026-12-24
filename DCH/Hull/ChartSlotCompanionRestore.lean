module

public import DCH.Hull.ChartSlotCompanionReady
import Mathlib.Tactic

/-! Code for reversing the temporary companion links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

def restore (R : ℕ) : Ops R :=
  ops [.read (head R) 4 (temp R),.read (head R) 0 (spare R),.write (temp R) 7 (spare R),
       .read (head R) 1 (spare R),.write (temp R) 8 (spare R),.read (head R) 5 (head R)]

def restored (s : Machine R) (i : ℕ) (v : Fields) (w : Word) : Machine R :=
  ⟨Function.update (Function.update (Function.update s.reg (temp R) (.ptr i))
    (spare R) (v 8)) (head R) w,s.heap.insert i (low v)⟩

theorem apartRegs {a b : Fin 6} (ne : a≠b) : localReg R a≠localReg R b :=
  fun e => ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))

theorem restore_exec (addr : s.reg (head R)=.ptr b) (ne : b≠i)
    (one : s.heap.lookup i=some (mask v z b)) (two : s.heap.lookup b=some (highPart v i w)) :
    (restore R).exec s=some (restored s i v w) := by
  have done_ : Function.update (Function.update (mask v z b) 7 (v 7)) 8 (v 8)=low v := by
    funext j;fin_cases j <;> rfl
  have arg : s.reg (localReg R 0)=.ptr b := addr
  have e0 : highPart v i w 0=v 7 := rfl
  have e1 : highPart v i w 1=v 8 := rfl
  have e4 : highPart v i w 4=.ptr i := rfl
  have e5 : highPart v i w 5=w := rfl
  simp [restore,ops,Script.exec,Atom.exec,Store.put,restored,head,temp,spare,arg,two,one,
    Finmap.lookup_insert_of_ne _ ne,e0,e1,e4,e5,done_,
    Function.update_of_ne (apartRegs (a:=0) (b:=2) (by decide)),
    Function.update_of_ne (apartRegs (a:=0) (b:=4) (by decide)),
    Function.update_of_ne (apartRegs (a:=2) (b:=4) (by decide))]

def stop (R : ℕ) : Call R := (Atom.assignment (.constant 1 (copyTo R))).code
def sweep (R : ℕ) : Call R :=
  .repeatWhile (.equal (null R) (copyTo R)) (head R)
    (.branch (.equal (head R) (null R)) (stop R) ((restore R).code (head R)))

def cleanup (R : ℕ) : Call R := .seq (head R) (Atom.assignment (.clear (copyTo R))).code (sweep R)

theorem growing_cleanup (R : ℕ) : RecordFields.Growing (cleanup R) :=
  (growing_atom _).seq (((growing_atom _).branch (RecordFields.script_effect true _ _) _).loop _ _) _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
