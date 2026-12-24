module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericSlide
import Mathlib.Tactic

/-! Secondary-image refresh preserves the repeatable editor at all heights with the exact same identifier map and marker partition. -/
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

theorem BuiltIn.renew
    (keys : Preserves source (frozen c m h))
    (design : Zoning (atExtra c e') b k source ids layout_ marks)
    (layers : Layer c m h source epoch fb ids layout_ height nodeX)
    (prior : BuiltIn c m h source fb ids layout_ marks height nodeX) :
    BuiltIn (atExtra c e') b k source fb ids layout_ marks height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at layers
    exact LocalBottom.renew archive pub step design layers.1 keys layers.2.2 prior
  | succ n ih =>
    rw [Layer] at layers
    rw [BuiltIn] at prior ⊢
    have next := Room.slide archive pub step layers.2.2.1 prior.1.room
    refine ⟨⟨next.1,?_⟩,fun e he => ih (well_item layers.2.2.2 he) (prior.2 e he)⟩
    exact prior.1.directory.imp next.2 (fun page =>
      page.slide (c:=c) (e':=e') archive pub step layers.2.2.1 prior.1.room)

theorem Standing.renew
    (keys : Preserves source (frozen c m h))
    (design : Zoning (atExtra c e') b k source ids layout_ marks)
    (layers : Layer c m h source epoch fb ids layout_ height nodeX)
    (prior : Standing c m h source fb ids layout_ marks height nodeX) :
    Standing (atExtra c e') b k source fb ids layout_ marks height nodeX := by
  cases height with
  | zero =>
    rw [Layer] at layers
    exact local_writable archive pub step design layers.1 keys layers.2.2 prior
  | succ n =>
    rw [Layer] at layers
    rw [Standing] at prior ⊢
    exact ⟨(Room.slide archive pub step layers.2.2.1 prior.1).1,
      fun e he => BuiltIn.renew archive pub step keys design (well_item layers.2.2.2 he) (prior.2 e he)⟩

omit pub in
theorem StoredTree.renew
    (prior : StoredTree c m h source epoch fb ids layout_ marks height nodeX)
    (named : Housed c m h ids layout_)
    (keys : Preserves source (frozen c m h))
    (same : out.tree=epoch.tree) :
    StoredTree (atExtra c e') b k source out fb ids layout_ marks height nodeX ∧
      Housed (atExtra c e') b k ids layout_ := by
  have ready := prior.ready.renew archive keys step same
  have old := prior.ready.public_
  obtain ⟨fresh,stored⟩ := prior.zones.renew archive old step named
  refine ⟨⟨ready,fresh,prior.pages.renew archive old step keys fresh prior.ready.layers,?_⟩,stored⟩
  rw [same]
  exact prior.active

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
