module

public import DCH.Hull.ChartRankTable
import Mathlib.Tactic

/-! Read only the current header. At a vacancy or at the end of the
list the cursor stays put. Otherwise save its address and follow field three. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {prev : Word} {a : ℕ} {b : List (Route h)}

theorem Cursor.yes (c : Cursor s g ids prev) : go.target s=some true := by
  simp [go,Comparison.target,c.flag,c.zero]

theorem terminal (c : Cursor s g ids prev) (ev : probe.exec s=some t)
    (flag : t.reg 0=.scalar 1) (z : t.reg 9=.nil) :
    walk.Runs s t 11 s.size := by
  have exit_ : go.target t=some false := by simp [go,Comparison.target,flag,z]
  have step := probe.sound 0 ev
  have full := Routine.while_step (reg:=0) c.yes step.1 (Routine.while_done exit_)
  exact full.mono (by decide) (by rw [step.2];simp)

theorem Cursor.empty (c : Cursor s g [] prev) :
    walk.Runs s (s.put 0 (.scalar 1)) 11 s.size := by
  refine terminal c ?_ rfl (by exact c.zero)
  simp [probe,stop,assign,Script.exec,Comparison.target,c.here,c.zero,Atom.exec,Assignment.eval]

def fetched (s : Mem) (n : ℕ) := s.put 2 (.scalar n)

theorem Cursor.room (c : Cursor s g (a::ids) prev)
    (row : HeaderAt addr s.heap a b (front ids .nil)) (small : b.length+1<g) :
    walk.Runs s ((fetched s b.length).put 0 (.scalar 1)) 11 s.size := by
  obtain ⟨r,rd,_,_,size,_⟩ := row
  refine terminal c ?_ rfl (by exact c.zero)
  have lt : b.length<g-1 := by omega
  simp [probe,stop,assign,Script.exec,Comparison.target,c.here,c.zero,Atom.exec,Assignment.eval,
    rd,size,Store.put,c.full,lt,fetched]

def advanced (s : Mem) (n a : ℕ) (ids : List ℕ) :=
  ((fetched s n).put 1 (.ptr a)).put 10 (front ids .nil)

theorem Cursor.next (c : Cursor s g (a::ids) prev)
    (row : HeaderAt addr s.heap a b (front ids .nil)) (full : ¬b.length+1<g) :
    let u := advanced s b.length a ids
    probe.exec s=some u ∧ Cursor u g ids (.ptr a) ∧ Preserved s u := by
  obtain ⟨r,rd,_,_,size,next⟩ := row
  have no : ¬b.length<g-1 := by omega
  refine ⟨?_,⟨c.flag,rfl,c.full,c.zero,rfl⟩,?_⟩
  · simp [probe,carry,ops,Script.exec,Comparison.target,c.here,c.zero,Atom.exec,Assignment.eval,
      rd,size,Store.put,c.full,no,fetched,advanced,next]
  · exact (((Preserved.same s).put 2 _ (by decide)).put 1 _ (by decide)).put 10 _ (by decide)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
