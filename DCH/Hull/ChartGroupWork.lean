module

public import DCH.Hull.ChartGroupGather
import Mathlib.Tactic

/-! Return pointers to the first leaf, the first join and the result.
An empty sequence of joins returns the input block directly. -/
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

variable {d : Slot.Table h} {xs' : List (Route h)} {r : Route h}
  {p : Slot.Payload} {roots : Route h → Slot.Payload}

def enter : Text := .seq (ops [.assignment (.copy 8 0),.assignment (.copy 2 10)]) look
def work : Code := .seq 11 (enter.code 11) reductions
def program : Code := .seq 11 collect work

theorem enter_runs (s : Mem) (buf : Buffer frame s.heap (x::xs) a)
    (start : s.reg 8=.ptr x.addr) (end_ : s.reg 2=.ptr a) (zero : s.reg 11=.nil) :
    ∃t,(enter.code 11).Runs s t 9 s.size ∧ t.heap=s.heap ∧
      Cursor t a (x::xs) ∧ t.reg 8=s.reg 8 ∧ t.reg 10=.ptr a := by
  let v := (s.put 0 (.ptr x.addr)).put 10 (.ptr a)
  obtain ⟨ev,cur⟩ := look_ok v buf.line rfl end_ zero
  have init_ : (ops [.assignment (.copy 8 0),.assignment (.copy 2 10)]).exec s=some v := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,start,end_]
  have ev' : enter.exec s=some (peeked v a xs) := by
    change ((ops [.assignment (.copy 8 0),.assignment (.copy 2 10)]).exec s).bind look.exec=_
    rw [init_];exact ev
  exact ⟨peeked v a xs,(enter.sound 11 ev').1,rfl,cur,rfl,rfl⟩

structure Job (frame : Rows 6) (t : Mem) (inputs joins : List Cell) (root : Cell)
    (b : ℕ) : Prop where
  buffer : Buffer frame t.heap (inputs++joins) b
  order : Order inputs joins root
  count : joins.length+1=inputs.length
  begin_ : t.reg 8=atHead (inputs++joins) b
  next : t.reg 10=atHead joins b
  result : t.reg 0=.ptr root.addr
  zero : t.reg 11=.nil

theorem work_runs (s : Mem) (buf : Buffer frame s.heap (x::xs) a)
    (start : s.reg 8=.ptr x.addr) (end_ : s.reg 2=.ptr a) (zero : s.reg 11=.nil) :
    ∃t b zs root,work.Runs s t (19*xs.length+11) (s.size+xs.length) ∧
      Job frame t (x::xs) zs root b := by
  obtain ⟨v,run,same,cur,saved,forks⟩ := enter_runs s buf start end_ zero
  have middle : Buffer frame v.heap ([]++(x::xs)) a := by rw [same];exact buf
  obtain ⟨t,b,zs,root,loop,held,full,ptr,ord,len,first⟩ :=
    reductions_runs v middle cur xs.length rfl
  have together := Routine.seq_runs 11 run loop
  refine ⟨t,b,zs,root,together.mono (by omega) ?_,full,ord,by simp [len],
    held.1.trans (saved.trans start),held.2.1.trans (forks.trans first.symm),
    ptr,held.2.2.trans cur.zero⟩
  have := run.output_size;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
