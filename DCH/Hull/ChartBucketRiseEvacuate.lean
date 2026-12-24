module

public import DCH.Hull.ChartBucketRiseCapture
import Mathlib.Tactic

/-! Run the reverse-and-evacuate procedure on physical event rows. The
old archive only contains permanent endpoint rows, so none of the
separator addresses are retained by the result. -/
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}


theorem evacuate_runs (limit : NavigationCompare.clock=N) (large : 256≤c.exponent)
    (s : Split.Log.Wide) (logical : Packet.Current c epoch)
    (old : Archive c h m (Split.staged c epoch x) q fb)
    (ready : Stream.Stable c h m (Split.staged c epoch x) fb w)
    (temp : Payload.Temp h q s.heap view [i,j])
    (raw : Raw c.page c.tag view fb (s.reg (Split.Log.low 0)) (s.reg (Split.Log.low 1)) (Split.changed c epoch x).events) :
    ∃t b k,Split.Log.dispatch.Runs s t
      k (c.space s.heap m+(Split.changed c epoch x).events.length+Buckets.spare c) ∧
      Arena.SpineAt (F:=4) 5 t.heap [i,j] ∧
      Split.Log.Returned c epoch x q fb w h (clearedRows t.heap [i,j]) m b ∧ estimate N c epoch x m b k := by
  have held := Split.Log.extended ready temp.physical.base
  have before := temp.extend old
  obtain ⟨f,tree,rows,away⟩ := held.footprint
  have saved : Split.Retained c s.heap m view :=
    ⟨temp.reads,fun _ hj => Or.inr (Finset.disjoint_left.mp before.apart hj)⟩
  obtain ⟨both,l,r⟩ := Split.Log.union saved (show Split.Retained c s.heap m f from ⟨rows,away⟩)
  have links : Split.Log.Heads c (view ∪ f) (Split.changed c epoch x).events := by
    intro e he n hn
    have mem := Split.Log.event_nodes large x logical e he n hn
    obtain ⟨v,rd,link⟩ := tree.links n mem
    exact ⟨old.index.routing.active n mem,v,r _ v rd,link⟩
  obtain ⟨t,b,k,run,done,paid⟩ := Split.Log.dispatch_runs limit large s x logical
    (LeafPage.lift_archive old temp.physical.base) held both (raw.mono l) links
  have step := temp.release (e:=c.extra) old.index done.step
  have size := temp.cost (e:=c.extra) old.index done.step
  have space := done.space
  rw [temp.space old.index] at space
  refine ⟨t,b,k,run,temp.survive (e:=c.extra) old.index done.step,?_,paid⟩
  exact ⟨Split.Log.released old done.archive step,step,Split.stable ready step rfl,by omega⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
