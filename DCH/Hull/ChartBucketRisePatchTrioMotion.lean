module

public import DCH.Hull.ChartBucketRisePatchTrioSlide
import Mathlib.Tactic

/-! Keep independent projected leaf editors and marker ownership through the actual image-update step. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {left right : Parent} {mk ml mr : ℕ}

variable {tX : Tier n}
open NavigationBuildMachine (Bounds)
open Patch (Foot Pin Shell Ports)

def Housed (c : Config) (m : Fleet) (h : Rows 6) (ids : Finset ℕ) (layout_ : ℕ→Layout) :=
  ∀i∈ids,Reserved c m h (c.page i) (layout_ i)

variable (archive : Archive c h m epoch (frozen c m h) fb)
    (pub : Public c h) (step : (atExtra c e').step h k m b out.db)
include archive pub step

theorem Zoning.renew
    (design : Zoning c m h source ids layout_ marks)
    (named : Housed c m h ids layout_) :
    Zoning (atExtra c e') b k source ids layout_ marks ∧ Housed (atExtra c e') b k ids layout_ := by
  have occupied : Housed (atExtra c e') b k ids layout_ := fun i hi =>
    reserved archive pub step (named i hi) (archive.index.joint.allocated _ (design.active i hi))
  have seen (i) (hi : i∈ids) : marker k (layout_ i).descriptor=some (.ptr (marks i)) := by
    have mv := advance archive pub step (named i hi) (archive.index.joint.allocated _ (design.active i hi))
    rw [Shield.marker,mv.descriptor];exact design.mark _ hi
  refine ⟨⟨design.active,seen,?_,design.split,?_,design.payload⟩,occupied⟩
  · intro i hi
    obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi
    exact envelope_live (occupied j hj).physical (seen j hj) hit
  · apply Finset.disjoint_left.mpr
    intro i hi mem
    obtain ⟨j,hj,_⟩ := Finset.mem_biUnion.mp hi
    have mv := advance archive pub step (named j hj) (archive.index.joint.allocated _ (design.active j hj))
    exact mv.shift (design.live hi) (Finset.disjoint_left.mp design.secondary hi) mem

theorem local_writable
    (design : Zoning (atExtra c e') b k source ids layout_ marks)
    (member : z.1∈ids)
    (keys : Preserves source (frozen c m h))
    (global : Writable c m h source fb z (layout_ z.1))
    (prior : Writable c m (mask h (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1)) :
    Writable (atExtra c e') b (mask k (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1) := by
  let p := c.page z.1
  let a := layout_ z.1
  let A := outsideZones c layout_ marks ids z.1
  have member_ := archive.index.joint.allocated _ global.active
  have mv := advance archive pub step global.reserved member_
  have fresh := transition archive pub step keys global
  have current : Aligned (atExtra c e') (masked a p (mask k A) (images c b)) fb z a := by
    have old := prior.align
    change Aligned c (masked a p (mask h A) (images c m)) fb z a at old
    rw [masked,kept_mask,as_pane] at old ⊢
    exact old.imp (fun _ _ row => Slide.located mv row)
  have payload : Preserves source (mask k A) :=
    design.source_ (zoneSet_mono (Finset.erase_subset ..))
      (fun _ _ rd => a.subset p k _ _ (fresh.table.keys _ _ rd))
  exact writable_under fresh (design.restrict member member_ fresh.reserved) current payload

theorem LocalBottom.renew
    (design : Zoning (atExtra c e') b k source ids layout_ marks)
    (member : z.1∈ids)
    (keys : Preserves source (frozen c m h))
    (global : Writable c m h source fb z (layout_ z.1))
    (prior : LocalBottom c m (mask h (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1)) :
    LocalBottom (atExtra c e') b (mask k (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1) := by
  let A := outsideZones c layout_ marks ids z.1
  have member_ := archive.index.joint.allocated _ global.active
  have mv := advance archive pub step global.reserved member_
  obtain ⟨tab,⟨_,shown⟩,bound⟩ := prior
  refine ⟨local_writable archive pub step design member keys global tab,
    ⟨_,Slide.display mv (A:=A) shown⟩,?_⟩
  unfold ReadyRoot at bound ⊢
  exact Carry.to_slot (Slide.bounds (c:=c) mv (A:=A) (entry_:=Carry.key c c.page 1 z) global.active rfl bound)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
