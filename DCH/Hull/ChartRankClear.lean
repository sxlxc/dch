module

public import DCH.Hull.ChartRankRewrite
import Mathlib.Tactic

/-! After the join the consumed ranks are all empty. Detach one
header and push it onto the suffix, retaining its allocation link. -/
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
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

/- 0 is the loop flag, 3 the scalar one, 4 zero, 5 the selected slot,
6 the release head, 7 the new table, 9 nil, 10 the cut, 11 the cursor. -/
def recycle : Text := ops [.read 11 3 2,.write 11 0 9,.write 11 1 9,.write 11 2 4,
  .write 11 3 7,.assignment (.copy 11 7),.assignment (.copy 2 11)]

def resetStep : Text := .branch (.equal 11 10) stop recycle
def reset : Code := .repeatWhile go 0 (resetStep.code 0)

def cleared (r : Slot.Row) (w : Word) : Slot.Row := ![.nil,.nil,.scalar 0,w,r 4,r 5]

def moved (s : Mem) (next : Word) (a : ℕ) (k : Rows 6) : Mem :=
  ⟨(((s.put 2 next).put 7 (.ptr a)).put 11 next).reg,k⟩

structure Pending (s : Mem) (ids : List ℕ) (end_ : Word) (start : Word) : Prop where
  flag : s.reg 0=.nil
  zero : s.reg 4=.scalar 0
  root : s.reg 7=start
  blank : s.reg 9=.nil
  last : s.reg 10=end_
  current : s.reg 11=front ids end_
  separate : ∀i∈ids,Word.ptr i≠end_

variable {end_ start : Word} {a : ℕ} {r : Slot.Row}

theorem Pending.going (old : Pending s ids end_ start) :
    go.target s=some true := by simp [go,Comparison.target,old.flag,old.blank]

theorem Pending.execute (old : Pending s (a::ids) end_ start)
    (heap : s.heap=m ∪ frame) (hit : m.lookup a=some r) (next : r 3=front ids end_) :
    let k := m.insert a (cleared r start)
    let u := moved s (front ids end_) a (k ∪ frame)
    resetStep.exec s=some u ∧ Pending u ids end_ (.ptr a) ∧ Rewrite m k [a] := by
  have ne := old.separate a (.head _)
  refine ⟨?_,⟨old.flag,old.zero,rfl,old.blank,old.last,rfl,
    fun i h => old.separate i (.tail _ h)⟩,Rewrite.patch hit rfl⟩
  have written : Function.update (Function.update (Function.update (Function.update r 0 .nil)
      1 .nil) 2 (.scalar 0)) 3 start=cleared r start := by
    funext i;fin_cases i <;> rfl
  have rd : s.heap.lookup a=some r := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]
  simp [resetStep,Script.exec,Atom.exec,Assignment.eval,Comparison.target,old.current,old.last,ne,
    recycle,ops,rd,Store.put,old.blank,old.root,old.zero,next,moved,written]
  rw [heap,Finmap.insert_union]

theorem Pending.finish (old : Pending s [] end_ start) :
    reset.Runs s (s.put 0 (.scalar 1)) 18 s.size := by
  have ev : resetStep.exec s=some (s.put 0 (.scalar 1)) := by
    simp [resetStep,stop,assign,Script.exec,Comparison.target,old.current,old.last,Atom.exec,Assignment.eval]
  have done_ : go.target (s.put 0 (.scalar 1))=some false := by
    simp [go,Store.put,Comparison.target,old.blank]
  exact (Routine.while_step (reg:=0) old.going ((resetStep.sound 0 ev).1)
    (Routine.while_done done_)).mono (by decide) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
