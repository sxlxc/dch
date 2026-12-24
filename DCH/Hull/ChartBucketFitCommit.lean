module

public import DCH.Hull.ChartBucketFitApply
public import DCH.Hull.ChartBucketFitCheck
public import DCH.Hull.ChartBucketFitSpace
public import DCH.Hull.ChartBucketRenewPublish
import Mathlib.Tactic

/-! Publish a report batch on the editable hierarchy, after any number
of endpoint changes. This is the common suffix of the initializer and
the nonempty command. The working registers are those of Renew. -/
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

namespace Feed
open Renew (high Cursor)
open Merger.Physical.BridgeCode (Script Atom ops)
open Sentinels.Symbolic (endpoints)
open Sentinels.Symbolic (Report)

variable {frame : Rows 6} {N M : ℕ} {src dst : Renew.Mem} {rep : Report} {rs : List Report}
    {row : Batch.Cell} {ticket : Point→ℕ} {ids : List ℕ} {cur : Word}


def commit : Renew.Prog := .seq (high 6) (Renew.restore.code (high 6)) (Stream.transaction.bank 8)

def allocation (c : Config) (n : ℕ) (ids : List ℕ) (rs : List Report) :=
  7*n+8*(ids.length+Stream.count rs)+1+spare c

def reserved (c : Config) (frame : Rows 6) (n : ℕ) (ids : List ℕ) (rs : List Report) :=
  allocation c (n-frame.keys.card) ids rs+frame.keys.card

structure Committed (M : ℕ) (c : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) (m b : Fleet) (e : Extras)
    (src dst : Renew.Mem) (z : Parent) (a : Layout) (time : ℕ) : Prop where
  root : dst.reg (high 1)=c.root
  side : dst.reg (high 2)=src.reg (high 2)
  edit : Framed (atExtra c e) b dst.heap frame (Stream.actual c epoch ids ticket rs) fb q z a (dst.reg (high 2))
  cache : Checked (atExtra c e) (Stream.actual c epoch ids ticket rs) z
  descriptors : Retained c src.heap dst.heap
  applied : Renew.Applied M c epoch (frozen c m (mask src.heap frame.keys)) fb ids ticket rs
    (mask src.heap frame.keys) (mask dst.heap frame.keys) m b e
    (dst.reg (high 2)) time (src.reg (high 0))

theorem commit_runs (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (src : Renew.Mem)
    (old : Framed c m src.heap frame (Stream.inserted c epoch rs) fb q z a (src.reg (high 2)))
    (checked : Checked c (Stream.inserted c epoch rs) z)
    (root : src.reg (high 1)=c.root)
    (gone : Packet.LineStack c q (src.reg (high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (src.reg (high 0)) rs)
    (logical : Stream.Legal c epoch ids ticket rs) :
    ∃dst b e time,commit.Runs src dst (9+time) (reserved c frame src.size ids rs) ∧
      Committed M c epoch q frame fb ids ticket rs m b e src dst z a time := by
  obtain ⟨u,first,heap,packet,resident,nav,lines,saved⟩ := Renew.restore_runs src
  rw [←packet] at born
  rw [←lines] at gone
  have ptr := resident.trans root
  have state : Stream.Stable c (mask src.heap frame.keys) m (Stream.inserted c epoch rs) fb
      ((Renew.asStream u).reg (Stream.high 2)) := by rw [nav];exact old.edit.stable
  have union : (Renew.asStream u).heap=mask src.heap frame.keys ∪ frame := heap.trans old.split.1
  obtain ⟨t,b,e,time,after,run,eq,apart,done⟩ := Renew.install_runs compareTime large (Renew.asStream u)
    union old.split.2 old.edit.archive state ptr
    (old.edit.continuation.gone _ _ gone) (old.edit.continuation.born _ _ _ born) logical
  rw [packet,nav] at done
  rw [packet] at born
  let dst := t.extend (u.extra (R:=Stream.R+5) (K:=8))
  have last := Stream.transaction.bank_runs (u.extra (R:=Stream.R+5) (K:=8)) run
  unfold Renew.asStream at last
  rw [Store.extend_base] at last
  have both := Routine.seq_runs (high 6) first last
  have stable (j) : dst.reg (high j)=src.reg (high j) := (Renew.saved u t j).trans (saved _)
  refine ⟨dst,b,e,time,both.mono le_rfl ?_,(stable 1).trans root,stable 2,?_,
    checked.extra (by rw [←Stream.actual_eq,Payload.tree]) _,?_,?_⟩
  · have limit := space_le old.edit.archive.index
    rw [old.size] at limit
    unfold reserved allocation Stream.maximum Store.size
    omega
  · rw [stable]
    exact Framed.mk_of (h:=dst.heap) eq apart (old.edit.applied born done)
  · apply Retained.covered old.edit.archive.index old.split.2 old.split.1 done.state.index apart eq
    exact fun i hi => done.transition.descriptors _ hi
  · have local_ : mask dst.heap frame.keys=after := masked_frame (h:=dst.heap) eq apart
    rw [stable,local_];exact done

end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
