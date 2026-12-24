module

public import DCH.Hull.ChartBucketRisePatchTrioHouse
import Mathlib.Tactic

/-! Transport a whole editable parent page, including a synchronized descriptor when that page is below the root. -/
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

variable (archive : Archive c h m epoch (frozen c m h) fb)
    (pub : Public c h) (step : (atExtra c e').step h k m b out.db)
include archive pub step

theorem Room.slide
    (data : Data c m h source fb n height parent a)
    (old : Room (mask h (images c m)) fb c.tag (c.page parent.1) a
      (namedStore c c.page (height+1) parent)) :
    let st := namedStore c c.page (height+1) parent
    let next := mask k (images c b)
    Room next fb c.tag (c.page parent.1) a st ∧
    (MountedRoom (mask h (images c m)) fb c.tag (c.page parent.1) a.header st →
      MountedRoom next fb c.tag (c.page parent.1) a.header st) := by
  let p := c.page parent.1
  let next := mask k (images c b)
  have member := archive.index.joint.allocated _ data.active
  have mv := advance archive pub step data.stored member
  have res := reserved archive pub step data.stored member
  obtain ⟨f,pin,A,page_,arity,held,side_,apart,lay⟩ := old
  have current := Houses.renew_mask mv res held page_ side_
  have fresh : Foot id (Pin id (Carry.slot (Arena.project next)) fb c.tag (Arena.project next))
      (Arena.project next) (namedStore c c.page (height+1) parent).dir pin A := by
    apply lay.move
    · intro i hi
      have mem := List.mem_toFinset.mp (held.group hi)
      exact Slide.local_row mv res (by simp [Layout.mask,mem])
        (fun eq => mv.contents.external.2.1 (eq ▸ mem))
    · intro e mem v arg borrowed
      obtain ⟨_,_,tip,j,live,site⟩ := find_entry (data.children c.page (fun _ _ => rfl)) mem
      exact Slide.local_pin mv live site borrowed tip.2
  refine ⟨⟨f,pin,A,page_,arity,current,side_,apart,fresh⟩,?_⟩
  rintro ⟨g,other,B,pg,_,_,visible,seen⟩
  have installed := held.face.certify visible (page_.trans pg.symm) lay seen
  refine ⟨f,pin,A,page_,held.header.symm,arity,⟨current.face,?_,?_⟩,fresh⟩
  · have page_ := Slide.local_row mv res (i:=f.page) (by rw [page_];exact List.mem_cons_self)
      (by rw [page_];exact mv.contents.base.distinct)
    exact page_.trans installed.read
  · have desc := Slide.local_row mv res (i:=f.descriptor)
      (by rw [←held.desc];exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [←held.desc];exact mv.contents.tip.external.1)
    exact desc.trans installed.descriptor

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
