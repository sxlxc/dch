module

public import DCH.Hull.ChartBucketRisePatchSourcePages
import Mathlib.Tactic

/-! Place an executable chart in a new surrounding heap and extend its read-only input by fresh rows. -/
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

variable {N M : ℕ} {rs : List Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {before : Seek.Full} {extra : Fin 16→Word} {dst' : Up.Wide}
local notation "ξ" => NavigationRoute.port
open Perturb Filter

open NavigationSpliceRepack (hide)

variable {nextFrame : Rows 6}

theorem StoredTree.expandSource
    (prior : StoredTree c m h source epoch fb ids layout_ marks height nodeX)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (keep : Preserves h k)
    (saved : Preserves q k)
    (fresh : ∀i∈q.keys,i∈h.keys → i∈source.keys) :
    StoredTree c m k q epoch fb ids layout_ marks height nodeX := by
  have design := prior.zones.enlarge keep fresh
  have headers := fleet_headers archive.index.joint (fun _ _ rd => rd)
  have ready := attach keep archive prior.ready
  exact ⟨⟨ready.root_,ready.ptr,Layer.sourceChange ready.layers design saved,ready.distinct,
    ready.limit,ready.public_⟩,design,
    Standing.enlargeSource keep headers design saved prior.ready.layers prior.pages,prior.active⟩

theorem Endpoint.expandSource
    (old : Endpoint c m h frame epoch fb source w)
    (outside : Preserves nextFrame k)
    (keep : Preserves (mask h frame.keys) (mask k nextFrame.keys))
    (saved : Preserves q (frozen c m (mask k nextFrame.keys)))
    (fresh : ∀i∈q.keys,i∈(mask h frame.keys).keys → i∈source.keys)
    (keys_ : Catalog c q epoch fb) :
    Endpoint c m k nextFrame epoch fb q w := by
  have arc := (widen (LeafPage.lift_archive old.archive keep)).1
  have press : Preserves q (mask k nextFrame.keys) := fun _ _ rd => mask_keep _ _ _ _ (saved _ _ rd)
  obtain ⟨p,hp,base,row,rd,ptr⟩ := old.edge
  obtain ⟨n,t,ids,l,marks,state,assigned⟩ := old.pages
  exact ⟨outside,arc,Split.Log.extended old.stable keep,saved,keys_,
    ⟨p,hp,base,row,keep _ _ rd,ptr⟩,
    n,t,ids,l,marks,state.expandSource old.archive keep press fresh,assigned⟩

theorem Endpoint.reframe
    (old : Endpoint c m h frame epoch fb source w)
    (outside : Preserves nextFrame k)
    (keep : Preserves (mask h frame.keys) (mask k nextFrame.keys)) :
    Endpoint c m k nextFrame epoch fb source w := by
  have lift := (widen (LeafPage.lift_archive old.archive keep)).2
  exact old.expandSource outside keep (fun _ _ rd => lift _ _ (old.payload _ _ rd))
    (fun _ h _ => h) old.keys_

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
