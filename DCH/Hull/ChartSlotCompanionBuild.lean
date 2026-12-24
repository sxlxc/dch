module

public import DCH.Hull.ChartSlotCompanionPorts
import Mathlib.Tactic

/-! Attach a single new companion on the first high-field access. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

def allocate (j : Scratch R) : Call R :=
  ⟨2,0,fun i => if i=0 then .alloc j 1 else .halt⟩

def allocated (s : Machine R) (j : Scratch R) :=
  let b := Reserve.high s.heap
  (⟨Function.update s.reg j (.ptr b),s.heap.insert b (fun _ => .nil)⟩ : Machine R)

theorem alloc_runs (s : Machine R) (j : Scratch R) :
    (allocate j).Runs s (allocated s j) 1 (s.size+1) := by
  have run := Arena.blankPtr_runs (R:=R+2) (F:=7) s j
  exact run

def build (p : Fin R) : Ops R :=
  ops [.read (port p) 7 (spare R),.write (copyTo R) 0 (spare R),
       .read (port p) 8 (spare R),.write (copyTo R) 1 (spare R),
       .write (copyTo R) 4 (port p),.write (copyTo R) 5 (head R),
       .write (port p) 7 (tag R),.write (port p) 8 (copyTo R),
       .assignment (.copy (copyTo R) (head R))]

def built (s : Machine R) (v : Fields) (i b : ℕ) (z : ℕ) : Machine R :=
  ⟨Function.update (Function.update (Function.update s.reg (copyTo R) (.ptr b))
    (spare R) (v 8)) (head R) (.ptr b),paired s.heap z i b v (s.reg (head R))⟩

theorem top_words (v : Fields) (i : ℕ) (w : Word) (empty : v 9=.nil ∧ v 10=.nil) :
    Function.update (Function.update (Function.update (Function.update
      (fun _ : Fin 9 => Word.nil) 0 (v 7)) 1 (v 8)) 4 (.ptr i)) 5 w=highPart v i w := by
  funext r;fin_cases r <;> first | rfl | exact empty.1.symm | exact empty.2.symm

theorem build_exec (ok : View H reg s z xs) (ptr : reg p=.ptr i)
    (row : s.heap.lookup i=some (low v)) (empty : v 9=.nil ∧ v 10=.nil)
    (addr : b=Reserve.high s.heap) :
    (build p).exec (allocated s (copyTo R))=some (built s v i b z) := by
  have ne : i≠b := fun eq => Reserve.missing le_rfl
    (h:=s.heap) (addr ▸ eq ▸ Finmap.mem_of_lookup_eq_some row)
  have arg := (ok.ports _).trans ptr
  have e7 : low v 7=v 7 := rfl
  have e8 : low v 8=v 8 := rfl
  have link : s.reg (localReg R 1)=.ptr z := ok.stamp
  have swap (a : Record) (r : Record) :
      Finmap.insert i a (s.heap.insert b r)=Finmap.insert b r (s.heap.insert i a) := by
    apply Finmap.ext_lookup;intro j
    by_cases e : j=i
    · subst j;simp [Finmap.lookup_insert_of_ne _ ne]
    by_cases g : j=b
    · subst j;simp [Finmap.lookup_insert_of_ne _ ne.symm]
    simp [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ g]
  have move (a c r : Record) :
      Finmap.insert i a ((s.heap.insert b r).insert i c)=(s.heap.insert i a).insert b r :=
    (by rw [Finmap.insert_insert,swap])
  have skip (j k : Fin 6) (neq : j≠k) : localReg R j≠localReg R k :=
    fun e => neq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  simp [build,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,allocated,built,
    addr.symm,spare,copyTo,tag,head,arg,link,Finmap.lookup_insert_of_ne _ ne,row,
    e7,e8,paired,mask,move,top_words _ _ _ empty,
    Function.update_of_ne (skip 3 4 (by decide)),
    Function.update_of_ne (skip 0 3 (by decide)),
    Function.update_of_ne (skip 0 4 (by decide)),
    Function.update_of_ne (skip 1 3 (by decide)),
    Function.update_of_ne (skip 1 4 (by decide))]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
