module

public import DCH.Hull.ChartBucketPayload
import Mathlib.Tactic

/-! Allocate a shared chunk header, then copy reversed source arcs into
a forward publication packet. Fields zero and five carry the execution
and reclamation links respectively. The loop tests a null cursor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Payload
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open Batch (Cell Edits ValidArgs)
open Arena (front)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

abbrev Work := Store 14 6
abbrev Small := Script 14 6
abbrev Action := Routine 14 6

def mark : Small := .branch (.equal 3 12) (assign (.constant 1 11)) (assign (.clear 11))
def init : Small := ops [.write 7 0 0,.write 7 1 1,.write 7 2 2,
  .assignment (.copy 7 5),.assignment (.copy 7 6),.assignment (.clear 4),.assignment (.clear 12)]
def fetch : Small := ops [.read 3 1 8,.read 3 2 9,.read 3 3 10,.read 3 0 3]
def push : Small := ops [.write 7 0 4,.write 7 1 8,.write 7 2 9,.write 7 3 10,.write 7 4 6,.write 7 5 5,
  .assignment (.copy 7 4),.assignment (.copy 7 5)]
def alloc : Action := Arena.blankPtr (R:=10) (F:=4) 7
def marked (s : Work) := s.put 11 (ResidentCommands.marker (s.reg 3))
def start : Action := .seq 12 alloc ((init.seq mark).code 12)
def iteration : Action := .seq 12 (fetch.code 12) (.seq 12 alloc ((push.seq mark).code 12))
def more := Comparison.equal (11 : Fin 14) 12
def loop := Routine.repeatWhile more 12 iteration
def program : Action := .seq 12 start loop

structure Cursor (s : Work) (w : Word) (g : ℕ) (ids : List ℕ) : Prop where
  source : s.reg 3=w
  first : s.reg 4=front ids .nil
  head_ : s.reg 5=front (ids++[g]) .nil
  ptr : s.reg 6=.ptr g
  flag : s.reg 11=ResidentCommands.marker w
  null : s.reg 12=.nil

theorem mark_exec {s : Work} (z : s.reg 12=.nil) : mark.exec s=some (marked s) := by
  by_cases hit : s.reg 3=.nil <;>
    simp [mark,Script.exec,assign,Atom.exec,Assignment.eval,Comparison.target,z,marked,ResidentCommands.marker,hit]

def args (s : Work) := group (s.reg 0) (s.reg 1) (s.reg 2)

theorem start_runs {c : Config} {fb : Row} {s : Work} {q} (reads : Preserves q s.heap) :
    ∃t g view,start.Runs s t 19 (s.size+1) ∧
      Built c fb s.heap q t.heap view (args s) g [] [] ∧ Cursor t (s.reg 3) g [] ∧
      t.size=s.size+1 := by
  let g := s.heap.keys.sup Nat.succ
  let z : Work := ⟨Function.update s.reg 7 (.ptr g),s.heap.insert g (fun _ => .nil)⟩
  let x : Work := ⟨Function.update (Function.update (Function.update (Function.update z.reg 5 (.ptr g))
    6 (.ptr g)) 4 .nil) 12 .nil,s.heap.insert g (args s)⟩
  have emp : g∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have obtain_ : alloc.Runs s z 1 (s.size+1) := Arena.blankPtr_runs s 7
  have write : init.exec z=some x := by
    simp [init,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,x,z]
    congr 2;funext j;fin_cases j <;> rfl
  have test : mark.exec x=some (marked x) := mark_exec (by simp [x])
  have both : (init.seq mark).exec z=some (marked x) := by simp [Script.exec,write,test]
  have run := Routine.seq_runs 12 obtain_ ((init.seq mark).sound 12 both).1
  have size := obtain_.output_size
  have keys : (marked x).heap.keys=insert g s.heap.keys := by ext i;simp [x,marked,Store.put,Finmap.mem_keys]
  exact ⟨_,g,_,run.mono (by decide) (by omega),Built.start reads emp _ _ _,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by change (marked x).heap.keys.card=_;rw [keys,Finset.card_insert_of_notMem emp];rfl⟩

variable {c : Config} {fb : Row} {q base : Rows 6} {s : Work} {view g ids chunk}
variable {ys : Edits}

theorem iteration_runs (old : Built c fb base q s.heap view chunk g ids ys)
    {a row i d} (cur : Cursor s (.ptr a) g ids) (rd : q.lookup a=some row)
    (line : c.line i) (desc : row 1=.ptr (c.registry.nodes.address (.line i)))
    (ok : ValidArgs c q fb row chunk d) :
    ∃t b v,iteration.Runs s t 30 (s.size+1) ∧
      Built c fb base q t.heap v chunk g (b::ids) ((i,d)::ys) ∧ Cursor t (row 0) g (b::ids) ∧
      t.size=s.size+1 := by
  have read_ := old.temp.reads _ _ (old.temp.archive.base _ _ rd)
  let u := (((s.put 8 (row 1)).put 9 (row 2)).put 10 (row 3)).put 3 (row 0)
  have read : fetch.exec s=some u := by
    simp [fetch,ops,Script.exec,Atom.exec,Store.put,cur.source,read_,u]
  let b := s.heap.keys.sup Nat.succ
  let z : Work := ⟨Function.update u.reg 7 (.ptr b),s.heap.insert b (fun _ => .nil)⟩
  let cell := record row g (front ids .nil) (front (ids++[g]) .nil)
  let x : Work := ⟨Function.update (Function.update z.reg 4 (.ptr b)) 5 (.ptr b),s.heap.insert b cell⟩
  have emp : b∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have obtain_ : alloc.Runs u z 1 (s.size+1) := Arena.blankPtr_runs u 7
  have write : push.exec z=some x := by
    simp [push,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,x,z,u,cur.first,cur.head_,cur.ptr]
    congr 2;funext j;fin_cases j <;> rfl
  have test : mark.exec x=some (marked x) := mark_exec cur.null
  have both : (push.seq mark).exec z=some (marked x) := by simp [Script.exec,write,test]
  have run := Routine.seq_runs 12 (fetch.sound 12 read).1
    (Routine.seq_runs 12 obtain_ ((push.seq mark).sound 12 both).1)
  have size := obtain_.output_size
  have keys : (marked x).heap.keys=insert b s.heap.keys := by ext i;simp [x,marked,Store.put,Finmap.mem_keys]
  exact ⟨_,b,_,run.mono (by decide) (by omega),old.cons line desc ok emp,
    ⟨rfl,rfl,rfl,cur.ptr,rfl,cur.null⟩,by change (marked x).heap.keys.card=_;rw [keys,Finset.card_insert_of_notMem emp];rfl⟩

theorem loop_runs (old : Built c fb base q s.heap view chunk g ids ys) (w : Word)
    (cur : Cursor s w g ids) (xs : Edits) (source : Source c q fb chunk w xs) :
    ∃t js v,loop.Runs s t (32*xs.length+1) (s.size+xs.length) ∧
      Built c fb base q t.heap v chunk g js (xs.reverse++ys) ∧ Cursor t .nil g js := by
  induction xs generalizing view ys s ids w with
  | nil =>
    change w=.nil at source
    subst w
    have last : more.target s=some false := by simp [more,Comparison.target,cur.flag,cur.null,ResidentCommands.marker]
    exact ⟨_,_,_,Routine.while_done (reg:=12) (body:=iteration) last,old,cur⟩
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨a,row,rfl,rd,line,desc,args_,rest⟩ := source
    have test : more.target s=some true := by simp [more,Comparison.target,cur.flag,cur.null,ResidentCommands.marker]
    obtain ⟨u,b,f,run,built,next,sz⟩ := iteration_runs old cur rd line desc args_
    obtain ⟨t,js,v,last,done,fin⟩ := ih built (row 0) next rest
    have all_ := Routine.while_step test run last
    refine ⟨t,js,v,all_.mono ?_ ?_,?_,fin⟩
    · rw [List.length_cons];omega
    · rw [List.length_cons];omega
    · simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using done

theorem program_runs (reads : Preserves q s.heap) (xs : Edits)
    (source : Source c q fb (args s) (s.reg 3) xs.reverse) :
    ∃t g ids v,program.Runs s t (32*xs.length+21) (s.size+1+xs.length) ∧
      Built c fb s.heap q t.heap v (args s) g ids xs ∧ Cursor t .nil g ids := by
  obtain ⟨u,g,f,run,built,cur,sz⟩ := start_runs (c:=c) (fb:=fb) reads
  obtain ⟨t,ids,v,last,done,end_⟩ := loop_runs built _ cur _ source
  have all_ := Routine.seq_runs 12 run last
  rw [List.length_reverse,sz] at all_
  exact ⟨t,g,ids,v,all_.mono (by omega) (by omega),by simpa only [List.reverse_reverse,List.append_nil] using done,end_⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Payload
