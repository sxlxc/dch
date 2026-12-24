module

public import DCH.Hull.ChartGroupSemantics
import Mathlib.Tactic

/-! Gather the incoming block first, followed by old slots in rank
order. Register seven is the slot pointer and eight saves the start
of the queue for stream generation and reclamation. -/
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

def more : Text := .branch (.equal 7 11) (assign (.constant 1 9)) (assign (.clear 9))
def grab : Text := .seq (ops [.read 7 2 4,.read 7 3 5,.read 7 4 6,.read 7 0 7]) more
def importOne : Code := .seq 11 (grab.code 11) (enqueue false)
def importAll : Code := .repeatWhile loopTest 11 importOne
def setup : Text := .seq (ops [.assignment (.copy 3 8),.assignment (.copy 3 2),
  .assignment (.clear 11)]) more

def loadFirst : Code := .seq 11 reserve (.seq 11 (setup.code 11) (enqueue false))
def collect : Code := .seq 11 loadFirst importAll

structure Source (s : Mem) (a : ℕ) (d : Slot.Table h) (rs : List (Route h)) : Prop where
  here : s.reg 7=Slot.first d.addr rs
  end_ : s.reg 2=.ptr a
  active : s.reg 9=Slot.Batch.bit (Slot.first d.addr rs) .nil
  zero : s.reg 11=.nil

def payload (s : Mem) : Slot.Payload := ⟨s.reg 4,s.reg 5,s.reg 6⟩

theorem Source.stop (q : Source s a d []) : loopTest.target s=some false := by
  simp [loopTest,Comparison.target,q.active,q.zero,Slot.Batch.bit,Slot.first]

theorem Source.continue_ (q : Source s a d (r::xs')) : loopTest.target s=some true := by
  simp [loopTest,Comparison.target,q.active,q.zero,Slot.Batch.bit,Slot.first]

def initial (s : Mem) :=
  let t := minted s
  (((t.put 8 (t.reg 3)).put 2 (t.reg 3)).put 11 .nil).put 9 (Slot.Batch.bit (s.reg 7) .nil)

theorem first_runs (s : Mem) (here : s.reg 7=Slot.first d.addr xs') :
    ∃t a,loadFirst.Runs s t 24 (s.size+2) ∧
      Buffer s.heap t.heap [⟨nextId s,.leaf (payload s)⟩] a ∧
      t.reg 8=.ptr (nextId s) ∧ Source t a d xs' := by
  let v := initial s
  have ev : setup.exec (minted s)=some v := by
    by_cases eq : s.reg 7=.nil <;>
      simp [setup,more,ops,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,v,initial,minted,Slot.Batch.bit,eq]
  obtain ⟨run,fresh⟩ := reserve_runs s
  obtain ⟨add,ok⟩ := enqueue_leaf v (Buffer.start fresh) rfl (payload s) rfl rfl rfl
  have both := Routine.seq_runs 11 run (Routine.seq_runs 11 (setup.sound 11 ev).1 add)
  have size : v.size≤s.size+1 := run.output_size
  refine ⟨added v (nextId s) (.leaf (payload s)),nextId v,both.mono le_rfl
    (max_le (by omega) (max_le (run.output_size.trans (by omega)) (by omega))),
    ok,rfl,here,rfl,?_,rfl⟩
  rw [←here];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
