module

public import DCH.Hull.ChartBucketSplitOverflow
import Mathlib.Tactic

/-! Once the highest parent has been installed, walk the overflow log
from the top. The next lower overflow's parent is the old page of this
one. Every generated event joins both the bottom-up processing queue
and the temporary allocation chain, in the same order. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native.Historical (SideAt Preserves)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Registry.Native (fresh fresh_free)
open Arena (front)
open scoped Classical

abbrev Small := Registry.Native.Mem
abbrev Cmd := Registry.Native.Code
def mark : Cmd := .branch (.equal 0 7) (assign (.constant 1 6)) (assign (.clear 6))
def init : Cmd := .seq (ops [.assignment (.clear 7),.assignment (.clear 2)]) mark
def readRow : Cmd := ops [.read 0 0 3,.read 0 1 4,.read 0 3 5,.read 0 2 0]
def pack := LeafPage.emit 8 [(0,3),(1,4),(2,1),(3,5),(4,2),(5,2)]
def next : Cmd := .seq (ops [.assignment (.copy 3 1),.assignment (.copy 8 2)]) mark
def more : Comparison 14 := .equal 6 7
def copy := Routine.seq 13 (readRow.code 13) (.seq 13 pack (next.code 13))
def loop := Routine.repeatWhile more 13 copy
def reverseLog := Routine.seq 13 (init.code 13) loop

def row (v : Batch.Cell) (parent out : Word) : Batch.Cell :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (fun _ => .nil) 0 (v 0)) 1 (v 1)) 2 parent) 3 (v 3)) 4 out) 5 out

def Ready (s : Small) (input parent output : Word) :=
  s.reg 0=input ∧ s.reg 1=parent ∧ s.reg 2=output ∧ s.reg 7=.nil ∧ s.reg 6=ResidentCommands.marker input

def Heads (c : Config) (d : Rows 6) (xs : List Event) :=
  ∀e∈xs,∀j∈[e.old,e.sibling,e.parent],c.active j ∧
    ∃z,d.lookup (c.page j)=some z ∧ z 4=.ptr (c.registry.nodes.address (.head j))

variable {c : Config} {h k d base view : Rows 6} {m : Fleet} {fb : Row}
variable {w parent out : Word} {xs ys : List Event} {ids : List ℕ} {s : Small}

theorem queue_mono (ok : Queue c h fb w xs) (keep : Preserves h k) : Queue c k fb w xs := by
  induction xs generalizing w with
  | nil => exact ok
  | cons ev xs ih =>
    obtain ⟨i,z,head,rd,at_,tail⟩ := ok
    exact ⟨i,z,head,keep _ _ rd,at_.mono keep,ih tail⟩

def marked (s : Small) := s.put 6 (ResidentCommands.marker (s.reg 0))

theorem mark_exec (s : Small) (zero : s.reg 7=.nil) : mark.exec s=some (marked s) := by
  by_cases eq : s.reg 0=.nil <;>
    simp [mark,Script.exec,assign,Atom.exec,Assignment.eval,Comparison.target,zero,marked,
      ResidentCommands.marker,eq]

theorem init_runs (s : Small) :
    ∃t,(init.code 13).Runs s t 7 s.size ∧ t.heap=s.heap ∧ Ready t (s.reg 0) (s.reg 1) .nil := by
  let v := (s.put 7 .nil).put 2 .nil
  have ev : init.exec s=some (marked v) := by
    change (some v : Option Small) >>= mark.exec=_
    exact mark_exec v rfl
  exact ⟨marked v,(init.sound 13 ev).1,rfl,by simp [Ready,marked,v,Store.put]⟩

theorem copy_runs {i v} (input : Ready s (.ptr i) parent out) (rd : s.heap.lookup i=some v) :
    let a := fresh s.heap
    ∃t,copy.Runs s t 31 (s.size+1) ∧ t.heap=s.heap.insert a (row v parent out) ∧
      Ready t (v 2) (v 0) (.ptr a) := by
  let a := fresh s.heap
  let p := (((s.put 3 (v 0)).put 4 (v 1)).put 5 (v 3)).put 0 (v 2)
  have seen : readRow.exec s=some p := by
    simp [readRow,ops,Script.exec,Atom.exec,input.1,p,Store.put,rd]
  let u : Small := ⟨Function.update p.reg 8 (.ptr a),s.heap.insert a (row v parent out)⟩
  have write : pack.Runs p u 14 (s.size+1) := by
    unfold u
    rw [←input.2.1,←input.2.2.1]
    exact LeafPage.emit_runs p 8 [(0,3),(1,4),(2,1),(3,5),(4,2),(5,2)]
  let z := (u.put 1 (v 0)).put 2 (.ptr a)
  have zero : z.reg 7=.nil := input.2.2.2.1
  have tail : next.exec u=some (marked z) := by
    change (some z : Option Small) >>= mark.exec=_
    exact mark_exec z zero
  have all_ := Routine.seq_runs 13 (readRow.sound 13 seen).1
    (Routine.seq_runs 13 write (next.sound 13 tail).1)
  have sz := write.output_size
  exact ⟨marked z,all_.mono (by decide) (by omega),rfl,rfl,rfl,rfl,zero,rfl⟩

structure Built (c : Config) (fb : Row) (base d h view : Rows 6) (ids : List ℕ) (ys : List Event) : Prop where
  temp : Payload.Temp base d h view ids
  queue : Queue c view fb (front ids .nil) ys

theorem Built.push {ev : Event} {v : Batch.Cell} {a} (old : Built c fb base d h view ids ys)
    (live : Heads c d [ev]) (left : v 0=.ptr (c.page ev.old)) (right : v 1=.ptr (c.page ev.sibling))
    (root : parent=.ptr (c.page ev.parent)) (edge : v 3=.ptr a)
    (cut : SideAt fb c.tag d a (.separator (Key.named c.tag ev.leftHigh) (Key.named c.tag ev.rightLow)))
    {i} (new_ : i∉h.keys) :
    let z := row v parent (front ids .nil)
    Built c fb base d (h.insert i z) (view.insert i z) (i::ids) (ev::ys) := by
  let z := row v parent (front ids .nil)
  have next_ := old.temp.cons new_ z rfl
  have save : Preserves view (view.insert i z) := by
    intro j p rd
    exact (Finmap.lookup_insert_of_ne _ (fun (eq : j=i) => new_ (eq ▸
      Finmap.mem_of_lookup_eq_some (old.temp.reads _ _ rd)))).trans rd
  refine ⟨next_,i,z,rfl,Finmap.lookup_insert _,⟨⟨z,a,Finmap.lookup_insert _,left,right,root,edge,
    cut.mono next_.archive.base⟩,?_⟩,queue_mono old.queue save⟩
  intro j hj
  obtain ⟨used,p,rd,back⟩ := live ev List.mem_cons_self j hj
  exact ⟨used,p,next_.archive.base _ _ rd,back⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
