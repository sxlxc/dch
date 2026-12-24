module

public import DCH.Hull.ChartBucketFitPublish
import Mathlib.Tactic

/-! Initialize a writable hierarchy from the first two keys of any
nonempty legal report stack. All arguments come from the same public
command registers that the nonempty editor uses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

namespace Feed
open Renew (high Cursor)
open Merger.Physical.BridgeCode (Script Atom ops)
open Sentinels.Symbolic (Report endpoints)

variable {frame : Rows 6} {N M : ℕ} {src dst : Renew.Mem} {rep : Report} {rs : List Report}
    {row : Batch.Cell} {ticket : Point→ℕ} {ids : List ℕ} {cur : Word}


def readFirst : Renew.Code := ops [
  .read (high 0) 2 (Renew.low 1),.read (high 0) 3 (Renew.low 15)]
def ports : Fin 47 ↪ Fin Renew.width := ⟨Renew.low,by
  intro i j eq
  have val := congrArg Fin.val eq
  change PageKeyMachine.Width+i.val=PageKeyMachine.Width+j.val at val
  exact Fin.ext (Nat.add_left_cancel val)⟩

def construct : Renew.Prog := .seq (high 6) (readFirst.code (high 6)) (.seq (high 6)
  (RegisterMap.program First.program ports) (save.code (high 6)))

theorem construct_runs {own : Rows 6} (src : Renew.Mem) (union : src.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket (rep::rs))
    (born : Stream.Input c q fb ticket (src.reg (high 0)) (rep::rs)) :
    ∃dst post b a,construct.Runs src dst 41435 (src.size+86) ∧
      Staged c post m b epoch fb q frame [rep] src dst (initialRoot epoch rep) a := by
  obtain ⟨z,row,arg,rd,⟨i,j,lo,hi,lower,upper⟩,_⟩ := born
  have wide : Archive c src.heap m epoch (q ∪ frame) fb := by rw [union];exact First.attach old dis
  have previous_ : Preserves frame src.heap := by rw [union];exact First.recover dis
  have read := wide.reads _ _ (First.retain q frame _ _ rd)
  let w := (src.put (Renew.low 1) (.ptr i)).put (Renew.low 15) (.ptr j)
  have init : readFirst.exec src=some w := by
    simp [readFirst,ops,Script.exec,Atom.exec,Store.put,arg,read,lo,hi,w]
  let s := RegisterMap.gather ports w
  have lo_ : w.reg (Renew.low 1)=.ptr i := by simp [w,Store.put]
  have hi_ : w.reg (Renew.low 15)=.ptr j := by simp [w,Store.put]
  obtain ⟨v,post,b,a,run,ptr,state,cont,live,cost,previous⟩ := first_masked (A:=frame.keys)
    s wide empty blank logical lo_ hi_ lower upper (First.retain _ _)
      (by rw [Finmap.keys_union];exact Finset.subset_union_right)
      (fun i hi => dis i (Payload.kept old.reads hi))
  let u := RegisterMap.store ports w.reg v
  have build : (RegisterMap.program First.program ports).Runs w u 41425 (src.size+86) := by
    have call := RegisterMap.runs First.program ports w.reg run
    unfold s at call
    rw [RegisterMap.store_gather] at call
    exact call
  have in_ (j) : u.reg (Renew.low j)=v.reg j := RegisterMap.inside ports w.reg v.reg j
  have out (j) : u.reg (high j)=src.reg (high j) := by
    have eq : u.reg (high j)=w.reg (high j) := by
      apply RegisterMap.outside
      intro k h
      have ne := congrArg Fin.val h
      change PageKeyMachine.Width+k.val=PageKeyMachine.Width+65+j.val at ne
      omega
    rw [eq];simp [w,Store.put]
  let dst := (u.put (high 1) (u.reg (Renew.low 0))).put (high 2) (u.reg (Renew.low 1))
  have last : save.exec u=some dst := by simp [save,ops,Script.exec,Atom.exec,Assignment.eval,dst,Store.put]
  have all_ := Routine.seq_runs (high 6) (readFirst.sound (high 6) init).1
    (Routine.seq_runs (high 6) build (save.sound (high 6) last).1)
  have size : u.size≤src.size+86 := build.output_size
  have side : dst.reg (high 2)=v.reg 1 := by simp [dst,Store.put,in_]
  refine ⟨dst,post,b,a,all_.mono (by decide) (by omega),?_,
    first_checked empty (cont.logical _ _ _ _ logical) live,cont,?_,⟨?_,?_⟩,cost,Retained.of_kept wide.index previous⟩
  · rw [side];exact ⟨fun _ _ rd => previous _ _ (previous_ _ _ rd),state⟩
  · simp [dst,Store.put,in_,ptr]
  all_goals simp [dst,Store.put,out]

def skipFirst : Renew.Prog := .seq (high 6) (Renew.begin_.code (high 6)) (Renew.advance.code (high 6))

theorem skip_runs (src : Renew.Mem) (old : Framed c m src.heap frame epoch fb q z a (src.reg (high 2)))
    (valid : Checked c epoch z) (root : src.reg (high 1)=c.root)
    (arg : src.reg (high 0)=.ptr i) (rd : q.lookup i=some row) :
    ∃dst,skipFirst.Runs src dst 13 src.size ∧
      Advanced c c m m epoch epoch fb q frame src dst (row 0) z z a 0 := by
  obtain ⟨u,first,same,cur⟩ := Renew.init src root
  rw [arg] at cur
  have read : u.heap.lookup i=some row := by rw [same.heap];exact old.full.archive.reads _ _ (old.full.payload _ _ rd)
  obtain ⟨v,last,next,cursor⟩ := Renew.advance_runs (v:=u) cur read rfl (fun _ => rfl)
  have all_ := Routine.seq_runs (high 6) first last
  have size : u.size=src.size := congrArg (fun h => h.keys.card) same.heap
  have pins (j) (hj : j≤3) := (next.kept j hj).trans (same.kept j hj)
  refine ⟨v,all_.mono le_rfl (by omega),?_,valid,Continuation.id ..,?_,
    ⟨pins _ (by decide),pins _ (by decide)⟩,le_rfl,le_rfl,by rw [next.heap,same.heap];exact fun _ _ => rfl⟩
  · rw [next.heap,same.heap,pins 2 (by decide)];exact old
  · rw [pins 2 (by decide)];exact cursor

end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
