module

public import DCH.Hull.ChartBucketFitReady
import Mathlib.Tactic

/-! The caller keeps its pending reports on a disjoint source heap.
Endpoint growth preserves both kinds of handles and the semantics of
the rest of the batch. Reopening a parent is a change of root only. -/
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

open Filter Perturb
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

theorem line_stack (cont : Continuation c post q q' fb) (keep : Preserves h k)
    (stack : Packet.LineStack c h w ids) : Packet.LineStack (reopen post root) k w ids := by
  induction ids generalizing w with
  | nil => exact stack
  | cons j js ih =>
    obtain ⟨i,row,rfl,rd,live,ptr,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,(cont.line _).mpr live,
      ptr.trans (congrArg Word.ptr (cont.labels j live).symm),ih tail⟩

theorem arc_stack {xs} (cont : Continuation c post q q' fb) (keep : Preserves h k)
    (stack : Packet.ArcStack c h fb ticket w xs) :
    Packet.ArcStack (reopen post root) k fb ticket w xs := by
  induction xs generalizing w with
  | nil => exact stack
  | cons z zs ih =>
    obtain ⟨i,row,rfl,rd,live,ptr,pair,tail⟩ := stack
    rw [←cont.tag] at pair
    exact ⟨i,row,rfl,keep _ _ rd,(cont.line _).mpr live,
      ptr.trans (congrArg Word.ptr (cont.labels _ live).symm),Payload.pair_mono pair keep,ih tail⟩

theorem report_stack (cont : Continuation c post q q' fb) (keep : Preserves h k)
    (stack : Stream.Input c h fb ticket w rs) :
    Stream.Input (reopen post root) k fb ticket w rs := by
  induction rs generalizing w with
  | nil => exact stack
  | cons z zs ih =>
    obtain ⟨i,row,rfl,rd,pair,arcs,tail⟩ := stack
    rw [←cont.tag] at pair
    exact ⟨i,row,rfl,keep _ _ rd,Payload.pair_mono pair keep,arc_stack cont keep arcs,ih tail⟩

theorem reopen_legal (old : Stream.Legal c epoch ids ticket rs) :
    Stream.Legal (reopen c root) epoch ids ticket rs := by
  filter_upwards [old] with η p
  obtain ⟨z,simple⟩ := p
  let w := z.old.state
  let cur : Packet.Catalog (reopen c root) epoch η :=
    ⟨⟨w.order,w.shadow,w.decoder,w.tag,w.state,w.point,w.activity,w.sound,w.domain,w.blocks,
      w.parts,w.few,w.ticket,w.published,w.pool,w.scope,w.injective,w.enrolled,w.good,w.rows⟩,
      z.old.registry⟩
  exact ⟨⟨cur,z.frame,z.gone,z.drop,z.published,z.apart,z.blocks,z.parts,z.few,z.ticketed,z.transform,
    z.now,z.ordered,z.labels,z.past,z.track,z.room⟩,simple⟩

theorem resume (cont : Continuation c post q q' fb) (keep : Preserves h k) :
    Continuation c (reopen post root) h k fb :=
  ⟨keep,cont.point,cont.tag,cont.exponent,cont.line,cont.labels,
    fun _ _ => line_stack cont keep,fun _ _ _ => report_stack cont keep,
    fun _ _ _ _ arg => reopen_legal (cont.logical _ _ _ _ arg)⟩

theorem Ready.hit (old : Ready c m h epoch fb source z a w) :
    Ready c m h (First.reserve epoch) fb source z a w := by
  obtain ⟨d,v,keep,away⟩ := old.stable.footprint
  exact ⟨old.root_,old.ptr,First.reserve_ok old.archive,⟨d,⟨v.hierarchy,v.links⟩,keep,away⟩,
    old.edge,old.pub,old.tab,old.contents,old.header,old.safe,old.term,old.align,old.tip,old.keys_,old.payload⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
