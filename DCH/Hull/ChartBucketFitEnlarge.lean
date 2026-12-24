module

public import DCH.Hull.ChartBucketFitMaintain
import Mathlib.Tactic

/-! Extend the editable hierarchy with a caller frame or a batch of
fresh cursor rows. Only the latter is made part of the key source. -/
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


theorem Ready.attach (old : Ready c m h epoch fb source z a w) (keep : Preserves h k) :
    Ready c m k epoch fb source z a w := by
  have stable := Split.Log.extended old.stable keep
  have vault := a.mono (c.page z.1) keep
  have hide : Preserves (masked a (c.page z.1) h (images c m))
      (masked a (c.page z.1) k (images c m)) := NavigationSpliceRepack.hide vault (images c m).toList
  have contents : Contains k a (c.page z.1) (m (c.page z.1)) :=
    NavigationSpliceRepack.lift old.contents (NavigationSpliceRepack.hide keep _)
  obtain ⟨row,rd,link⟩ := old.tab.head
  obtain ⟨now,extend⟩ := widen (LeafPage.lift_archive old.archive keep)
  refine ⟨old.root_,old.ptr,now,stable,old.edge.mono (NavigationSpliceRepack.projected keep),?_,
    ⟨⟨_,_,contents⟩,Split.Log.spine old.tab.spine keep,⟨row,keep _ _ rd,link⟩,old.tab.distinct,
      old.tab.measured,old.tab.ordinary,old.tab.history,fun j hj => Payload.kept keep (old.tab.live j hj),
      fun _ _ read => vault _ _ (old.tab.keys _ _ read),old.tab.canonical,move old.tab.alignment vault⟩,
    contents,old.header,old.safe,old.term.mono hide,move old.align hide,?_,old.keys_,
      fun _ _ read => extend _ _ (old.payload _ _ read)⟩
  · intro j hj v hit
    obtain ⟨_,first,_⟩ := (old.archive.index.joint.fleet.slots _ hj).ports
    obtain rfl := Option.some.inj (hit.symm.trans (keep _ _ first))
    exact old.pub _ hj _ first
  · intro i marker
    apply old.tip
    rw [Shield.marker,keep _ _ rd] at marker
    rw [Shield.marker,rd];exact marker

theorem Ready.expand (old : Ready c m h epoch fb source z a w)
    (keep : Preserves source q) (view : Preserves q (frozen c m h))
    (external_ : Preserves q (a.kept (c.page z.1) h)) :
    Ready c m h epoch fb q z a w := by
  have tab := old.tab
  exact ⟨old.root_,old.ptr,old.archive,old.stable,old.edge,old.pub,
    ⟨tab.resident,tab.spine,tab.head,tab.distinct,tab.measured,tab.ordinary,tab.history,
      tab.live,external_,tab.canonical,tab.alignment⟩,
    old.contents,old.header,old.safe,old.term,old.align,old.tip,old.keys_.mono keep,view⟩

theorem Ready.extend {ids} (old : Ready c m h epoch fb source z a w) (add : Payload.Temp h source k q ids) :
    Ready c m k epoch fb q z a w := by
  have now := old.attach add.physical.base
  have original {i} {v} (rd : q.lookup i=some v) (mem : i∈source.keys) :
      source.lookup i=some v := (add.archive.frame _ mem).symm.trans rd
  apply now.expand add.archive.base
  · intro i row rd
    have mem : i∈q.keys := Finmap.mem_of_lookup_eq_some rd
    rw [add.archive.keys] at mem
    rcases Finset.mem_union.mp mem with hi|hi
    · exact now.payload _ _ (original rd hi)
    have free := Finset.disjoint_left.mp (add.free old.archive.index) hi
    rw [frozen,mask_lookup,ite_eq_right free,add.reads _ _ rd]
  · intro i row rd
    have mem : i∈q.keys := Finmap.mem_of_lookup_eq_some rd
    rw [add.archive.keys] at mem
    rcases Finset.mem_union.mp mem with hi|hi
    · exact now.tab.keys _ _ (original rd hi)
    have free : i∉a.mask (c.page z.1) :=
      fun h => Finset.disjoint_left.mp add.physical.fresh (old.tab.live _ h) hi
    rw [a.outside _ _ free,add.reads _ _ rd]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
