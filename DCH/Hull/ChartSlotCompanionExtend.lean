module

public import DCH.Hull.ChartSlotCompanionBuild
import Mathlib.Tactic

/-! Charge one allocation when the temporary words are first needed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

def probe (p : Fin R) : Ops R := .atom (.read (port p) 7 (temp R))
def reuse (p : Fin R) : Ops R := .atom (.read (port p) 8 (copyTo R))
def extend (p : Fin R) : Call R :=
  .seq (head R) (allocate (copyTo R)) ((build p).code (head R))
def prepare (p : Fin R) : Call R :=
  .seq (head R) ((probe p).code (head R))
    (.branch (.equal (temp R) (tag R)) ((reuse p).code (head R)) (extend p))

structure Selected (s : Machine R) (b i z : ℕ) (xs : Links) (v : Fields) (w : Word) : Prop where
  addr : s.reg (copyTo R)=.ptr b
  first : s.heap.lookup i=some (mask v z b)
  second : s.heap.lookup b=some (highPart v i w)
  pair : (i,b)∈xs

theorem extend_runs (ok : View H reg s z xs) (ptr : reg p=.ptr i) (rd : H.lookup i=some v)
    (row : s.heap.lookup i=some (low v)) (empty : v 9=.nil ∧ v 10=.nil)
    (off : i∉xs.map Prod.fst) :
    ∃u b,(extend p).Runs s u 20 (s.size+1) ∧
      View H reg u z ((i,b)::xs) ∧ Selected u b i z ((i,b)::xs) v (s.reg (head R)) := by
  let b := Reserve.high s.heap
  let k := built s v i b z
  have free : b∉s.heap := Reserve.missing le_rfl
  have ne : i≠b := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some row)
  have one := alloc_runs s (copyTo R)
  have two := ((build p).sound (head R) (build_exec ok ptr row empty (b:=b) rfl)).1
  have skip (j l : Fin 6) (neq : j≠l) : localReg R j≠localReg R l :=
    fun e => neq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  refine ⟨k,b,(Routine.seq_runs _ one two).mono le_rfl (max_le le_rfl one.output_size),
    ⟨⟨?_,?_,?_⟩,?_⟩,?_,(Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _),
    Finmap.lookup_insert _,List.mem_cons_self⟩
  · exact (show k.reg (head R)=.ptr b from Function.update_self ..).symm ▸
      ok.data.pair rd off free
  · simp [k,built,tag,head,copyTo,spare,Function.update_of_ne (skip 1 0 (by decide)),
      Function.update_of_ne (skip 1 4 (by decide)),Function.update_of_ne (skip 1 3 (by decide))]
    exact ok.stamp
  · simp [k,built,null,head,copyTo,spare,Function.update_of_ne (skip 5 0 (by decide)),
      Function.update_of_ne (skip 5 4 (by decide)),Function.update_of_ne (skip 5 3 (by decide))]
    exact ok.zero
  · intro j;simp [k,built,head,copyTo,spare,ok.ports]
  simp [k,built,head,copyTo,spare,Function.update_of_ne (skip 3 0 (by decide)),
    Function.update_of_ne (skip 3 4 (by decide))]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
