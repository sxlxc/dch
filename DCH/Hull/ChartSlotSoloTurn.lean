module

public import DCH.Hull.ChartSlotSoloAllocate
import Mathlib.Tactic

/-! A reverse step reads one sibling source cell and the corresponding visible child occurrence. Both cursors move to their predecessors before the next gate is tested. -/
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

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

def start (X : List Cell) (stop : Word) := nextAt (X.map Cell.addr) stop
def bit (w stop : Word) : Word := if w=stop then .scalar 1 else .nil
def test_ : Script16 := .branch (.equal 6 7) (assign (.constant 1 8)) (assign (.clear 8))
def readBoth : Script16 := ops [.read 6 2 11,.read 5 0 12,.read 6 8 14,.read 5 8 15]
def shift : Script16 := .seq (ops [.assignment (.copy 13 0),
  .assignment (.copy 14 6),.assignment (.copy 15 5)]) test_
def turn : Code := .seq 0 (readBoth.code 0) (.seq 0 issue (shift.code 0))
def gate : Comparison 16 := .equal 4 8
def walk : Code := .repeatWhile gate 0 turn

structure Ports (s : Machine) (node : ℕ) (v w stop : Word) : Prop where
  parent : s.reg 3=.ptr node
  zero : s.reg 4=.nil
  child : s.reg 5=v
  shell : s.reg 6=w
  guard_ : s.reg 7=stop
  test : s.reg 8=bit w stop

def Saved (s t : Machine) : Prop :=
  ∀i : Fin 16,i∈[1,2,3,4,7,9,10] → t.reg i=s.reg i

theorem Saved.trans (p : Saved s t) (r : Saved t u) : Saved s u :=
  fun i h => (r i h).trans (p i h)

structure Pair (q : Model) (d : JoinDelete.Physical.Directory) (H : Rows 9)
    (x y : Cell) (w v : Word) : Prop where
  handle : FingerTree.Code.read H x.addr 2=some (.ptr (q.loc x.point))
  sibling : FingerTree.Code.read H x.addr 8=some w
  payload : Merger.Physical.SourceSplice.HasPayload H y
  child : FingerTree.Code.read H y.addr 8=some v
  point : y.point=x.point
  base : y.base=d.base x.point
  loc : q.loc x.point∈q.es.map Item.addr
  apart : x.addr∉q.es.map Item.addr
  active : q.loc x.point∈H.keys

theorem test_exec (s : Machine) :
    test_.exec s=some (s.put 8 (bit (s.reg 6) (s.reg 7))) := by
  by_cases eq : s.reg 6=s.reg 7 <;>
    simp [test_,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,bit,eq]

theorem turn_runs (ports : Ports s node (.ptr y.addr) (.ptr x.addr) stop)
    (pair : Pair q d s.heap x y w v) :
    ∃t,turn.Runs s t 33 (s.size+1) ∧ Saved s t ∧ t.reg 0=.ptr (newest s.heap) ∧
      t.heap=push s.heap y.base node (q.loc x.point) y.addr (s.reg 0) ∧ Ports t node v w stop := by
  obtain ⟨r,hit,handle⟩ := Option.map_eq_some_iff.mp pair.handle
  obtain ⟨g,found,base⟩ := Option.map_eq_some_iff.mp pair.payload.1
  have shell : r 8=w := by simpa [FingerTree.Code.read,hit] using pair.sibling
  have child : g 8=v := by simpa [FingerTree.Code.read,found] using pair.child
  let a := (((s.put 11 (.ptr (q.loc x.point))).put 12 (.ptr y.base)).put 14 w).put 15 v
  have first : readBoth.exec s=some a := by
    simp [readBoth,ops,Script.exec,Atom.exec,Store.put,ports.child,ports.shell,a,hit,found,
      base,shell,child,handle]
  have make := issue_runs (s:=a) ports.parent ports.child (show a.reg 11=.ptr (q.loc x.point) from rfl)
    (show a.reg 12=.ptr y.base from rfl) pair.active
  let b := posted a y.base node (q.loc x.point) y.addr
  let c := ((b.put 0 (b.reg 13)).put 6 w).put 5 v
  let t := c.put 8 (bit w stop)
  have move : (ops [.assignment (.copy 13 0),.assignment (.copy 14 6),
      .assignment (.copy 15 5)]).exec b=some c := rfl
  have last : shift.exec b=some t := by
    rw [shift,Script.exec,move,Option.bind_some,test_exec,show c.reg 7=stop from ports.guard_]
    rfl
  have go := Routine.seq_runs 0 (readBoth.sound 0 first).1
    (Routine.seq_runs 0 make (shift.sound 0 last).1)
  have cap : b.size≤s.size+1 := make.output_size
  refine ⟨t,go.mono (by decide) ?_,?_,rfl,rfl,ports.parent,ports.zero,rfl,rfl,ports.guard_,rfl⟩
  · change max s.size (max (s.size+1) b.size)≤s.size+1
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
