module

public import DCH.Hull.ChartSlotSoloNext
import Mathlib.Tactic

/-! Allocate one new visible occurrence, write the public handle and permanent downward link, and flip the old visibility bit. One iteration uses one fresh row. -/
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

abbrev Machine := Store 16 9
abbrev Code := Routine 16 9
abbrev Script16 := Merger.Physical.BridgeCode.Script 16 9
open Merger.Physical.BridgeCode (Script Atom ops assign)
open JoinDelete.Physical (Directory)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open JoinDelete.Physical.JoinLevel (alloc allocated alloc_runs)
open FingerTree.Code (insertKeys)
abbrev newest := JoinDelete.Physical.JoinLevel.rootOf

def row (base node loc child : ℕ) (next : Word) : Fin 9 → Word :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update JoinDelete.Physical.JoinLevel.blank 0 (.ptr base)) 1 next) 2 (.ptr node)) 3 (.ptr loc)) 5 (.ptr child)

def push (H : Rows 9) (base node loc child : ℕ) (next : Word) :=
  setField (H.insert (newest H) (row base node loc child next)) loc 2 (.ptr loc)

def write : Script16 := ops [.write 13 0 12,.write 13 1 0,.write 13 2 3,
  .write 13 3 11,.write 13 5 5,.write 11 2 11]
def issue : Code := .seq 0 alloc (write.code 0)
def posted (s : Machine) (base node loc child : ℕ) : Machine :=
  ⟨(allocated s).reg,push s.heap base node loc child (s.reg 0)⟩

theorem fresh (H : Rows 9) : newest H∉H.keys :=
  fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h)

variable {base loc child : ℕ}

theorem issue_runs (top : s.reg 3=.ptr node) (arg : s.reg 5=.ptr child)
    (handle : s.reg 11=.ptr loc) (payload : s.reg 12=.ptr base) (live : loc∈s.heap.keys) :
    issue.Runs s (posted s base node loc child) 14 (s.size+1) := by
  obtain ⟨r,hit⟩ := Finmap.mem_iff.mp live
  have ne : loc≠newest s.heap := fun eq => fresh _ (eq ▸ live)
  have ev : write.exec (allocated s)=some (posted s base node loc child) := by
    simp [write,ops,Script.exec,Atom.exec,allocated,posted,push,row,setField,newest,
      top,arg,handle,payload,Finmap.insert_insert,Finmap.lookup_insert_of_ne _ ne,hit]
  have run := Routine.seq_runs 0 (alloc_runs s) ((write.sound 0 ev).1)
  exact run.mono (by decide) (max_le le_rfl (alloc_runs _).output_size)

theorem push_old (live : loc∈H.keys) {a : ℕ} (ha : a∈H.keys) (f : Fin 9) :
    FingerTree.Code.read (push H base node loc child w) a f =
    if a=loc ∧ f=2 then some (.ptr loc) else FingerTree.Code.read H a f := by
  have ne : a≠newest H := fun eq => fresh _ (eq ▸ ha)
  have more : loc∈(H.insert (newest H) (row base node loc child w)).keys := by
    rw [insertKeys];exact Finset.mem_insert_of_mem live
  rw [push,set_read more,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ ne];rfl

theorem push_cell (live : loc∈H.keys) :
    (push H base node loc child w).lookup (newest H)=some (row base node loc child w) := by
  have ne : newest H≠loc := fun eq => fresh _ (eq.symm ▸ live)
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp live
  rw [push,setField,Finmap.lookup_insert_of_ne _ ne.symm,lk]
  exact (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)

theorem push_keys :
    (push H base node loc child w).keys=insert (newest H) H.keys := by
  rw [push,set_keys,insertKeys]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
