module

public import DCH.Hull.ChartGroupEnqueue
import Mathlib.Tactic

/-! Two consecutive queue entries supply one join. The loop finishes
when the successor of the current entry is the reserved blank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

def mark : Text := .branch (.equal 1 2) (assign (.constant 1 9)) (assign (.clear 9))
def look : Text := .seq (.atom (.read 0 0 1)) mark
def move : Text := .seq (Script.atom (.read 1 0 0)) look
def loopTest : Comparison 12 := .equal 9 11
def combine : Code := .seq 11 (enqueue true) (move.code 11)
def reductions : Code := .repeatWhile loopTest 11 combine

structure Cursor (s : Mem) (a : ℕ) (xs : List Cell) : Prop where
  current : s.reg 0=atHead xs a
  second : s.reg 1=atHead xs.tail a
  end_ : s.reg 2=.ptr a
  active : s.reg 9=Slot.Batch.bit (atHead xs.tail a) (.ptr a)
  zero : s.reg 11=.nil

def Held (s t : Mem) := t.reg 8=s.reg 8 ∧ t.reg 10=s.reg 10 ∧ t.reg 11=s.reg 11

theorem Held.trans {v : Mem} (p : Held s t) (q : Held t v) : Held s v :=
  ⟨q.1.trans p.1,q.2.1.trans p.2.1,q.2.2.trans p.2.2⟩

theorem Cursor.last (cur : Cursor s a [x]) : loopTest.target s=some false := by
  simp [loopTest,Comparison.target,cur.active,cur.zero,atHead,Slot.Batch.bit]

theorem Cursor.more (cur : Cursor s a (x::y::xs))
    (buf : Buffer frame s.heap (ys++x::y::xs) a) : loopTest.target s=some true := by
  have ne : y.addr≠a := by
    intro eq
    apply buf.earlier
    rw [←eq,List.map_append]
    exact List.mem_append_right _ (.tail _ (.head _))
  simp [loopTest,Comparison.target,cur.active,cur.zero,atHead,Slot.Batch.bit,ne]

theorem Line.suffix_ (ok : Line m a (ys++xs)) : Line m a xs := by
  induction ys with
  | nil => exact ok
  | cons _ _ ih => exact ih ok.2

def peeked (s : Mem) (a : ℕ) (xs : List Cell) :=
  (s.put 1 (atHead xs a)).put 9 (Slot.Batch.bit (atHead xs a) (.ptr a))

theorem look_ok (s : Mem) (q : Line s.heap a (x::xs)) (left : s.reg 0=.ptr x.addr)
    (end_ : s.reg 2=.ptr a) (zero : s.reg 11=.nil) :
    look.exec s=some (peeked s a xs) ∧ Cursor (peeked s a xs) a (x::xs) := by
  obtain ⟨⟨row,rd,link,_⟩,_⟩ := q
  refine ⟨?_,left,rfl,end_,rfl,zero⟩
  by_cases test : atHead xs a=.ptr a <;>
    simp [look,mark,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
      Store.put,peeked,Slot.Batch.bit,left,end_,rd,link,test]

theorem move_runs (s : Mem) (q : Line s.heap a (y::xs)) (right : s.reg 1=.ptr y.addr)
    (used : xs≠[]) (end_ : s.reg 2=.ptr a) (zero : s.reg 11=.nil) :
    ∃t,(move.code 11).Runs s t 6 s.size ∧ t.heap=s.heap ∧ Held s t ∧ Cursor t a xs := by
  obtain ⟨⟨row,rd,link,_⟩,rest⟩ := q
  cases xs with
  | nil => contradiction
  | cons x xs =>
    let t := s.put 0 (.ptr x.addr)
    have ev : (Script.atom (.read 1 0 0)).exec s=some t := by
      simp [Script.exec,Atom.exec,t,rd,right,link,atHead]
    obtain ⟨ev',cur⟩ := look_ok t (x:=x) (xs:=xs) (a:=a) rest rfl end_ zero
    have full : move.exec s=some (peeked t a xs) := by
      change ((Script.atom (.read 1 0 0)).exec s).bind look.exec=_
      rw [ev];exact ev'
    exact ⟨peeked t a xs,(move.sound 11 full).1,rfl,⟨rfl,rfl,rfl⟩,cur⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
