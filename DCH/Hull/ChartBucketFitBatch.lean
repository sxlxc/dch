module

public import DCH.Hull.ChartBucketFitEdit
import Mathlib.Tactic

/-! An entire command queue shares a read-only packet. The executed
loop retains the exact source of each canonical key and its measured
failed-containment list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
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

open Batch (Cells Edits Injective Safe)
variable {src dst : Batch.Mem} {xs : Edits} {f' : Extras} {time peak N : ℕ}

theorem links {head : Word} (packet : Cells c source fb head xs) : Support.Links c source source fb head xs := by
  induction xs generalizing head with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨p,q,row,chunk,rfl,rd,ptr,extra,_,_,ok,tail⟩ := packet
    refine ⟨p,q,row,chunk,rfl,rd,ptr,extra,?_,ih tail⟩
    intro v eq
    subst d
    exact ok.2.2.2

theorem Ready.batch (old : Ready c m src.heap epoch fb source z a w)
    (packet : Cells c source fb (src.reg (Batch.upper 0)) xs)
    (done : Batch.Done N c (frozen c m src.heap) fb epoch xs src dst m b e' time 6) :
    Ready (atExtra c e') b dst.heap (Batch.result c epoch xs) fb source z a w := by
  have mv : Motion c m src.heap epoch fb source z a w e' b dst.heap (Batch.result c epoch xs) :=
    ⟨old,done.step,Payload.tree ..⟩
  exact mv.ready done.archive (done.catalog source old.keys_ ((links packet).more old.payload))

theorem batch_runs (old : Ready c m src.heap epoch fb source z a w)
    (inj : Injective c) (packet : Cells c source fb (src.reg (Batch.upper 0)) xs) (safe : Safe c epoch xs) :
    ∃dst b e time,Batch.program.Runs src dst time (Batch.peak c src m xs) ∧
      Batch.Done NavigationCompare.clock c (frozen c m src.heap) fb epoch xs src dst m b e time 6 ∧
      Ready (atExtra c e) b dst.heap (Batch.result c epoch xs) fb source z a w := by
  obtain ⟨dst,b,e,time,run,done⟩ := Batch.program_runs inj xs old.archive (Payload.cells_mono packet old.payload) safe
  exact ⟨dst,b,e,time,run,done,old.batch packet done⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
