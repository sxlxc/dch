module

public import DCH.Hull.ChartBucketRisePreserve
import Mathlib.Tactic

/-! The new root is also a resident editable page. Its child spine
and both of its ownership lists are freshly allocated and survive
the insertion of the root into the registry. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


def rootLayout (d hd : ℕ) (ord nav : List ℕ) (cs : List Cell) (keys : ℕ→ℕ) : Layout :=
  ⟨d,hd,ord,nav,cs,keys⟩

variable {tag : Point→ℕ} (made : Fork c post m b h q k epoch i p d hd id_ pick node other fb tag cs ord nav A)
include made

theorem apart (keys : ℕ→ℕ) (j) (hj : j∈h.keys) :
    j∉(rootLayout d hd ord nav cs keys).mask p := by
  obtain ⟨cell,ordinary,history,site,desc,header⟩ := made.built.apart _ hj
  simp [Layout.mask,rootLayout,cell,ordinary,history,site,desc,header]

theorem root_storage (keys : ℕ→ℕ) :
    Storage k p (Enrol.start hd) (rootLayout d hd ord nav cs keys) ∧ marker k d=marker q d := by
  obtain ⟨_,rd,add⟩ := made.new_.added
  have before := made.built
  have res := enrolled before.created.resident rd add
  have spine : Spine k cs := ⟨before.spine.unique,before.spine.chain.move fun cell m =>
    add.same _ (before.spine.chain.live m) (before.external _ (List.mem_map_of_mem m)).2.2.1⟩
  obtain ⟨hdr,read,ptr⟩ := before.created.head
  have same := add.same _ (Finmap.mem_of_lookup_eq_some read) res.tip.distinct
  refine ⟨⟨?_,spine,⟨hdr,same.trans read,ptr⟩,rfl⟩,by rw [marker,marker,same]⟩
  apply NavigationSpliceRepack.restrict res cs spine.chain
  intro j mem
  obtain ⟨ordinary,history,site,desc,header⟩ := before.external j mem
  exact ⟨site,desc,header,ordinary,history,by simp⟩

theorem root_private (keys : ℕ→ℕ) :
    Private post b p (rootLayout d hd ord nav cs keys) := by
  let a := rootLayout d hd ord nav cs keys
  have before := made.built
  have res : Contains q a p (Enrol.start hd) := by
    apply NavigationSpliceRepack.restrict before.created.resident cs before.spine.chain
    intro j mem
    obtain ⟨ordinary,history,site,desc,header⟩ := before.external j mem
    exact ⟨site,desc,header,ordinary,history,by simp⟩
  have live := real res before.spine before.created.head
  obtain ⟨_,_,add⟩ := made.new_.added
  rw [made.new_.config,made.new_.fleet]
  intro j hj ne nh hit
  exact add.free made.new_.slot _ (live _ hit) ne nh
    (fun inside => apart made keys _ (made.before.joint.live inside) hit) hj

theorem root_reserved (keys : ℕ→ℕ) (old : frame.keys⊆h.keys)
    (guarded : A=frame.keys∪images post b) :
    Reserved post b (mask k frame.keys) p (rootLayout d hd ord nav cs keys) := by
  let a := rootLayout d hd ord nav cs keys
  obtain ⟨data,mark⟩ := root_storage made keys
  have slot : b p=Enrol.start hd := by rw [made.new_.fleet,Enrol.extend,Function.update_self]
  have free (i) (hi : i∈a.mask p) : i∉frame.keys := fun mem => apart made keys _ (old mem) hi
  have off (i) (hit : marker k d=some (.ptr i)) : i∉frame.keys ∧ i∉images post b := by
    rw [mark] at hit
    have clear := made.marker_ i hit
    rw [guarded] at clear
    exact not_or.mp (fun h => clear (Finset.mem_union.mpr h))
  refine ⟨?_,root_private made keys,?_⟩
  · rw [slot]
    exact data.restrict free (fun i hi => False.elim (Finset.notMem_empty i hi)) (fun _ hi => (off _ hi).1)
  · intro i hi
    change marker (mask k frame.keys) d=_ at hi
    rw [marker,lookup_mask _ (free d (by simp [a,rootLayout,Layout.mask]))] at hi
    exact (off i hi).2

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
