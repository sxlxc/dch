module

public import DCH.Hull.ChartBucketRiseWritable
public import DCH.Hull.ChartBucketFitPageTable
import Mathlib.Tactic

/-! Secondary transactions may change both child images. Verify all
the editability requirements on the resulting fleet, including the
child spines, the historical rows and the image-free terminal links. -/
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


variable (archive : Archive c h m epoch (frozen c m h) fb)
    (pub : Public c h) (step : (atExtra c e').step h k m b out.db)
include archive pub step

theorem advance (res : Reserved c m h p a) (member : p∈c.pages) :
    PageMotion c m h epoch fb p a e' b k out :=
  ⟨archive,pub,member,res.physical.contents,res.physical.header,res.private_,res.tip,
    res.physical.spine,res.physical.head,step⟩

theorem reserved (res : Reserved c m h p a) (member : p∈c.pages) :
    Reserved (atExtra c e') b k p a := by
  have mv := advance archive pub step res member
  obtain ⟨row,rd,ptr⟩ := res.physical.head
  exact ⟨⟨mv.replaced,mv.spine,⟨row,mv.descriptor.trans rd,ptr⟩,
    res.physical.header.trans (step.headers _).symm⟩,mv.clean,mv.tip.2⟩

theorem transition (payload : Preserves source (frozen c m h)) (old : Writable c m h source fb z a) :
    Writable (atExtra c e') b k source fb z a := by
  have member := archive.index.joint.allocated _ old.active
  have mv := advance archive pub step old.reserved member
  exact ⟨old.active,reserved archive pub step old.reserved member,mv.table old.table old.align payload,
    mv.alignment old.align⟩

theorem both {z' : Parent} (payload : Preserves source (frozen c m h))
    (old : Two c m h source fb z z' a a') :
    Two (atExtra c e') b k source fb z z' a a' :=
  ⟨transition archive pub step payload old.first,transition archive pub step payload old.second,old.apart⟩

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
