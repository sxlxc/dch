module

public import DCH.Hull.ChartBucketRisePatchSourceZones
import Mathlib.Tactic

/-! All lower-level writable images and both search directories survive a disjoint extension of the heap. -/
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

variable (keep : Preserves h k) (headers : FleetHeaders c m h)
    (design : Zoning c m k q ids layout_ marks) (saved : Preserves q k)

include keep headers design saved

theorem BuiltIn.enlargeSource
    (layers : Layer c m h source epoch fb ids layout_ height nodeX)
    (prior : BuiltIn c m h source fb ids layout_ marks height nodeX) :
    BuiltIn c m k q fb ids layout_ marks height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at layers
    rw [BuiltIn] at prior ⊢
    have read : FleetHeaders c m (mask h (outsideZones c layout_ marks ids nodeX.1)) :=
      fun _ hi _ rd => headers _ hi _ (mask_keep _ _ _ _ rd)
    have next := prior.more read (hide keep _)
    exact ⟨writable_source next.1 (design.localRead saved layers.1),next.2⟩
  | succ n ih =>
    rw [Layer] at layers
    rw [BuiltIn] at prior ⊢
    exact ⟨prior.1.more (hide keep _),fun e he => ih (well_item layers.2.2.2 he) (prior.2 e he)⟩

theorem Standing.enlargeSource
    (layers : Layer c m h source epoch fb ids layout_ height nodeX)
    (prior : Standing c m h source fb ids layout_ marks height nodeX) :
    Standing c m k q fb ids layout_ marks height nodeX := by
  cases height with
  | zero =>
    rw [Layer] at layers
    rw [Standing] at prior ⊢
    exact writable_source (writable_more prior (hide keep _)) (design.localRead saved layers.1)
  | succ n =>
    rw [Layer] at layers
    rw [Standing] at prior ⊢
    exact ⟨prior.1.mono (NavigationSpliceRepack.projected (hide keep _)),fun e he =>
      BuiltIn.enlargeSource keep headers design saved (well_item layers.2.2.2 he) (prior.2 e he)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
