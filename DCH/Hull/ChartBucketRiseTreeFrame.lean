module

public import DCH.Hull.ChartBucketRisePath
import Mathlib.Tactic

/-! The actual search uses the entire framed heap. Lift every local
certificate to that heap, and preserve the recursive representation
when an exact hit advances only the fresh-name counter. -/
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


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

variable {ids : Finset ℕ} {layout_ : ℕ→Layout}


theorem reserve_layer (old : Layer c m h source epoch fb ids layout_ height nodeX) :
    Layer c m h source (First.reserve epoch) fb ids layout_ height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at old ⊢
    obtain ⟨id_,ck,tab⟩ := old
    refine ⟨id_,⟨ck.extent,ck.members.weaken ?_,?_⟩,tab⟩
    · intro y hit
      exact ⟨hit.1,hit.2.1,hit.2.2.trans (Nat.le_succ _)⟩
    · exact fun i hi => (ck.limit i hi).trans_le (Nat.le_succ _)
  | succ n ih =>
    rw [Layer] at old ⊢
    exact ⟨old.1,old.2.1,relabel old.2.2.1 (Nat.le_succ _),old.2.2.2.weaken (fun _ v => ih v)⟩

theorem Hierarchy.hit (old : Hierarchy c m h source epoch fb height nodeX ids layout_)
    (hit : order c x (height+1) nodeX=.eq) :
    Hierarchy c m h source (Split.inserted c epoch x) fb height nodeX ids layout_ := by
  rw [inserted_hit old.root_ old.layers.cached hit]
  exact ⟨old.root_,old.ptr,reserve_layer old.layers,old.distinct,
    fun i hi => (old.limit i hi).trans_le (Nat.le_succ _),old.public_⟩

variable (keep : Preserves h k)
include keep

theorem enlarge_reserved (old : Reserved c m h p a) : Reserved c m k p a := by
  obtain ⟨row,rd,_⟩ := old.physical.head
  refine ⟨old.physical.save keep,old.private_,?_⟩
  intro i hit
  apply old.tip i
  rw [marker,rd]
  rwa [marker,keep _ _ rd] at hit

theorem enlarge_writable (old : Writable c m h source fb z a) :
    Writable c m k source fb z a := by
  have res := enlarge_reserved keep old.reserved
  have phys := res.physical
  have tab := old.table
  have low := a.mono (c.page z.1) keep
  exact ⟨old.active,res,⟨⟨_,_,phys.contents⟩,phys.spine,phys.head,tab.distinct,tab.measured,tab.ordinary,
    tab.history,phys.live,fun _ _ rd => low _ _ (tab.keys _ _ rd),tab.canonical,Flat.move tab.alignment low⟩,
    Flat.move old.align (NavigationSpliceRepack.hide low _)⟩

theorem enlarge_page {base : ℕ} (old : Data c m h source fb base height parent T) :
    Data c m k source fb base height parent T := by
  have low := T.mono (c.page parent.1) keep
  have pc := NavigationSpliceRepack.projected keep
  have same : Preserves (masked T (c.page parent.1) h (images c m))
      (masked T (c.page parent.1) k (images c m)) := NavigationSpliceRepack.hide low _
  refine ⟨old.active,enlarge_reserved keep old.stored,old.ordinary,old.history,old.length,old.distinct,
    fun _ _ rd => low _ _ (old.source_ _ _ rd),old.young,old.canonical,?_⟩
  intro page agree
  exact (old.children _ agree).imp (fun _ _ edge =>
    ⟨edge.1.mono pc,edge.2.1.mono (NavigationSpliceRepack.projected same),edge.2.2⟩)

theorem enlarge_layer (old : Layer c m h source epoch fb ids layout_ height nodeX) :
    Layer c m k source epoch fb ids layout_ height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at old ⊢
    exact ⟨old.1,old.2.1,enlarge_writable keep old.2.2⟩
  | succ n ih =>
    rw [Layer] at old ⊢
    exact ⟨old.1,old.2.1,enlarge_page keep old.2.2.1,old.2.2.2.weaken (fun _ v => ih v)⟩

theorem attach (archive : Archive c h m epoch q fb)
    (old : Hierarchy c m h source epoch fb height nodeX ids layout_) :
    Hierarchy c m k source epoch fb height nodeX ids layout_ := by
  refine ⟨old.root_,old.ptr,enlarge_layer keep old.layers,old.distinct,old.limit,?_⟩
  intro p hp row rd
  obtain ⟨_,before,_⟩ := (archive.index.joint.fleet.slots _ hp).ports
  obtain rfl := Option.some.inj (rd.symm.trans (keep _ _ before))
  exact old.public_ p hp _ before

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
