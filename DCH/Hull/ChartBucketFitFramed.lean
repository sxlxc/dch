module

public import DCH.Hull.ChartBucketFitRecovery
import Mathlib.Tactic

/-! A local writable endpoint directory with a disjoint caller frame.
We name the local heap by subtraction, which makes repeated calls
independent of the choice of a separating union. -/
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


structure Framed (c : Config) (m : Fleet) (h frame : Rows 6) (epoch : Epoch)
    (fb : Row) (q : Rows 6) (z : Parent) (a : Layout) (w : Word) : Prop where
  keeps : Preserves frame h
  edit : Ready c m (mask h frame.keys) epoch fb q z a w

theorem Framed.mk_of (union : h=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb q z a w) : Framed c m h frame epoch fb q z a w :=
  ⟨by rw [union];exact First.recover dis,by rw [masked_frame union dis];exact old⟩

theorem Framed.full (old : Framed c m h frame epoch fb q z a w) : Ready c m h epoch fb q z a w :=
  old.edit.attach (mask_keep _ _)

theorem Framed.split (old : Framed c m h frame epoch fb q z a w) :
    h=mask h frame.keys ∪ frame ∧ (mask h frame.keys).Disjoint frame :=
  extracted old.keeps

theorem Framed.size (old : Framed c m h frame epoch fb q z a w) :
    (mask h frame.keys).keys.card=h.keys.card-frame.keys.card := by
  rw [mask_keys,Finset.card_sdiff_of_subset (Payload.kept old.keeps)]

def Retained (c : Config) (h k : Rows 6) :=
  ∀i,c.line i → k.lookup (c.registry.nodes.address (.line i))=h.lookup (c.registry.nodes.address (.line i))

theorem Retained.trans {u} (prior : Retained c h k) (cont : Continuation c post q q' fb)
    (next : Retained post k u) : Retained c h u := by
  intro i hi
  have keep := next i ((cont.line _).mpr hi)
  rw [cont.labels _ hi] at keep
  exact keep.trans (prior _ hi)

theorem line_live (old : At c h m epoch) (hi : c.line i) :
    c.registry.nodes.address (.line i)∈h.keys :=
  old.joint.live (Finset.mem_union_right _ (BucketMemory.Native.loc_mem c.registry hi none))

theorem Retained.of_kept (old : At c h m epoch) (keep : Preserves h k) : Retained c h k := by
  intro i hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (line_live old hi)
  exact (keep _ _ rd).trans rd.symm

theorem Retained.covered (old : At c own m epoch) (dis : own.Disjoint frame)
    (union : h=own ∪ frame) (new_ : At (atExtra c e') after b out)
    (apart : after.Disjoint frame) (eq : k=after ∪ frame)
    (kept : Retained c own after) : Retained c h k := by
  intro i hi
  have mem : c.registry.nodes.address (.line i)∈after.keys := line_live (c:=atExtra c e') new_ hi
  rw [eq,Finmap.lookup_union_left_of_not_in (apart _ mem),union,
    Finmap.lookup_union_left_of_not_in (dis _ (line_live old hi))]
  exact kept i hi

theorem Retained.built (made : Built c post epoch fb z a r l u v slot j ord nav side left_ right_ root)
    (safe : Private post b (c.page z.1) a)
    (joint : Joint post.registry post.extra post.pages post.page post.point u.heap db.links b)
    (member : c.page z.1∈post.pages) (head : a.header=(b (c.page z.1)).header) :
    Retained post u.heap v.heap := by
  have keep := (external made safe joint).2
  have main : (b (c.page z.1)).region (c.page z.1)⊆ResidentFleet.region post.pages b :=
    fun _ h => Finset.mem_biUnion.mpr ⟨_,member,h⟩
  have page := main (Finset.mem_insert_self ..)
  have header : a.header∈ResidentFleet.region post.pages b := by
    rw [head];exact main (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  intro i hi
  have mem : post.registry.nodes.address (.line i)∈BucketMemory.Native.storage post.registry :=
    BucketMemory.Native.loc_mem post.registry hi none
  have sep := Finset.disjoint_left.mp joint.apart mem
  exact keep _ (Finset.mem_union_right _ mem) (fun eq => sep (eq.symm ▸ page))
    (fun eq => sep (eq.symm ▸ header))


end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
