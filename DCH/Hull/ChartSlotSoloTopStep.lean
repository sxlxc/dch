module

public import DCH.Hull.ChartSlotSoloTopHeader
import Mathlib.Tactic

/-! One iteration of upper replacement consumes the previous lower occurrence, creates its source and locator, and prepends the new occurrence with a downward link. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open JoinDelete.Physical.JoinLevel (alloc allocated alloc_runs)
open Merger.Physical.SourceSplice
open Merger.Physical (Extends)

def append : Script16 := ops [.write 13 0 12,.write 13 1 0,.write 13 2 3,
  .write 13 3 11,.write 13 5 6,.assignment (.copy 13 0),.assignment (.copy 14 6)]
def fetch : Script16 := ops [.read 6 0 12,.read 6 8 14]
def turn : Code := .seq 0 (fetch.code 0) (.seq 0 header
  (.seq 0 alloc (.seq 0 (append.code 0) (test_.code 0))))
def walk : Code := .repeatWhile gate 0 turn

structure Ports (s : Machine) (node dir : ℕ) (w stop : Word) : Prop where
  parent : s.reg 3=.ptr node
  zero : s.reg 4=.nil
  lower : s.reg 6=w
  guard_ : s.reg 7=stop
  test : s.reg 8=bit w stop
  directory : s.reg 9=.ptr dir

def Saved (s t : Machine) : Prop := ∀i : Fin 16,i∈[2,3,4,5,7,9,10] → t.reg i=s.reg i

def add (H : Rows 9) (x : Cell) (node dir : ℕ) (w v : Word) :=
  let K := insertPair H x.base dir v
  K.insert (newest K) (SingletonEdit.row x.base node (address H) x.addr w)

theorem turn_runs (arg : Ports s node dir (.ptr x.addr) stop)
    (payload : FingerTree.Code.read s.heap x.addr 0=some (.ptr x.base))
    (back : FingerTree.Code.read s.heap x.addr 8=some w) :
    ∃t,turn.Runs s t 52 (s.size+3) ∧ Saved s t ∧
      t.reg 0=.ptr (newest (insertPair s.heap x.base dir (s.reg 1))) ∧
      t.reg 1=.ptr (newest s.heap) ∧ t.heap=add s.heap x node dir (s.reg 0) (s.reg 1) ∧
      Ports t node dir w stop := by
  obtain ⟨r,lk,b⟩ := FingerTree.Code.fetch payload
  have prev : r 8=w := by simpa [FingerTree.Code.read,lk] using back
  let a := (s.put 12 (.ptr x.base)).put 14 w
  have first : fetch.exec s=some a := by
    simp [fetch,ops,Script.exec,Atom.exec,arg.lower,lk,b,prev,a,Store.put]
  obtain ⟨u,mid,heap,packet,label,keep⟩ := header_runs (s:=a) (base:=x.base) rfl arg.directory
  have top : u.reg 3=.ptr node := (keep 3 (by decide)).trans arg.parent
  have cell : u.reg 6=.ptr x.addr := (keep 6 (by decide)).trans arg.lower
  have base : u.reg 12=.ptr x.base := (keep 12 (by decide)).trans rfl
  have left : u.reg 14=w := (keep 14 (by decide)).trans rfl
  have original : u.reg 0=s.reg 0 := keep 0 (by decide)
  let y : Machine := ⟨(((allocated u).put 0 (.ptr (newest u.heap))).put 6 w).reg,
    (u.heap.insert (newest u.heap) (SingletonEdit.row x.base node (address s.heap) x.addr (s.reg 0)))⟩
  change u.reg 11=.ptr (address s.heap) at label
  have eq : append.exec (allocated u)=some y := by
    simp [append,ops,Script.exec,Atom.exec,Assignment.eval,y,allocated,newest,SingletonEdit.row,
      top,cell,base,left,original,label,Finmap.insert_insert,Store.put,Function.update]
  have test := test_exec y
  let t := y.put 8 (bit (y.reg 6) (y.reg 7))
  have full := Routine.seq_runs 0 (fetch.sound 0 first).1 (Routine.seq_runs 0 mid
    (Routine.seq_runs 0 (alloc_runs u) (Routine.seq_runs 0 (append.sound 0 eq).1
      (test_.sound 0 test).1)))
  have size : u.size≤s.size+2 := mid.output_size
  have more : y.size≤u.size+1 := ((append.sound 0 eq).1.output_size).trans (alloc_runs u).output_size
  have saved : Saved s t := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
  have guard_ : y.reg 7=stop := (saved 7 (by decide)).trans arg.guard_
  refine ⟨t,full.mono (by decide) ?_,saved,?_,packet,?_,(saved 3 (by decide)).trans arg.parent,
    (saved 4 (by decide)).trans arg.zero,rfl,guard_,?_,(saved 9 (by decide)).trans arg.directory⟩
  · change max s.size (max (s.size+2) (max (u.size+1) (max (allocated u).size y.size)))≤_
    have := (alloc_runs u).output_size
    omega
  · change Word.ptr (newest u.heap)=_;rw [heap];rfl
  · change u.heap.insert (newest u.heap) _=_
    rw [heap];rfl
  · exact congrArg (bit w) guard_

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
