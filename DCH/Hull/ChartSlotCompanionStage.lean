module

public import DCH.Hull.ChartSlotCompanionDetach
import Mathlib.Tactic

/-! Stage a represented empty-extractor chart for the full native density rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

def save : ExtractorMove.Code :=
  ops [.write 12 7 2,.read 12 1 10,.assignment (.clear 13),.assignment (.clear 14)]
def stage : Routine 16 9 := .seq 0 (save.code 0) drain
def saved (s : ExtractorMove.Mem) (X : List Cell) (root : ℕ) :=
  (⟨(((s.put 10 (head X)).put 13 .nil).put 14 .nil).reg,setField s.heap root 7 (s.reg 2)⟩ : ExtractorMove.Mem)

def staged (m : ExtractorMove.Mem) :=
  drained (saved m q.fork.upper root) q.fork.upper

theorem stage_runs (ext : Extends K m.heap) (arg : m.reg 12=.ptr root) :
    stage.Runs m (q.staged m) (7*(UpperChain (S∪T)).length+14) m.size := by
  let u := saved m q.fork.upper root
  have lk := ext _ _ q.parent.data
  have write : save.exec m=some u := by
    simp [save,ops,Script.exec,Atom.exec,Assignment.eval,u,saved,lk,arg,Store.put,setField,Function.update,JoinLevel.header]
  have hold : Merger.Physical.Preserves m.heap u.heap 7 :=
    by simpa [u,saved,setField,lk] using Merger.Physical.Preserves.edit lk 7 (m.reg 2)
  have chain := hold.chain (by decide) (by decide) (by decide) (ext.chain q.parent.level.cells)
  have run := drain_runs (m:=u) chain
    (by simp [u,saved,Store.put,Function.update])
    (by simp [u,saved,Store.put,Function.update])
    (by simp [u,saved,Store.put])
  have len := congrArg List.length q.fork.upperHull.points
  rw [List.length_map] at len
  have paid : (7*q.fork.upper.length+5)+1+8=7*(UpperChain (S∪T)).length+14 := by omega
  have first : (save.code 0).Runs m u 8 m.size := (save.sound 0 write).1
  exact (Routine.seq_runs 0 first run).mono (by omega) (max_le le_rfl first.output_size)

theorem upper_live_ (ext : Extends K m.heap) (c : Cell) (hc : c∈q.fork.upper) :
    c.addr∈(saved m q.fork.upper root).heap.keys := by
  simp only [saved,set_keys]
  exact (ext.chain q.parent.level.cells).live _ (List.mem_map_of_mem hc)

theorem staged_read (ext : Extends K m.heap) (i) (f) :
    FingerTree.Code.read (q.staged m).heap i f=
      if i∈q.fork.upper.map Cell.addr ∧ f=5 then some .nil
      else if i=root ∧ f=7 then some (m.reg 2) else FingerTree.Code.read m.heap i f := by
  change FingerTree.Code.read (stripped (saved m q.fork.upper root).heap q.fork.upper) i f=_
  rw [stripped_read (q.upper_live_ ext),saved]
  dsimp only
  rw [set_read (Finmap.mem_of_lookup_eq_some (ext _ _ q.parent.data))]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
