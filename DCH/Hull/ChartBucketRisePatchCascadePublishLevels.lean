module

public import DCH.Hull.ChartBucketRisePatchCascadePublishMetadata
import Mathlib.Tactic

/-! Reconstruct the layers of a staged hierarchy from local editable regions. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

def Interior (c : Config) (m : Fleet) (h : Rows 6) (layout_ : ℕ→Layout) :
    (n : ℕ) → Tier (n+1) → Prop
  | 0,_ => True
  | n+1,t =>
    Reserved c m h (c.page t.1) (layout_ t.1) ∧
    Metadata h c.page c.tag n t (layout_ t.1) ∧
    ∀e∈t.2.dir.items,Interior c m h layout_ n e.data

theorem levels
    (cache : Cached epoch.tree.extents (height+1) nodeX)
    (nd : (nodes (height+1) nodeX).Nodup)
    (range_ : ∀i∈nodes (height+1) nodeX,i<epoch.tree.fresh)
    (limit : ∀i,c.active i → i<epoch.tree.fresh)
    (design : Zoning c m h source ids layout_ marks)
    (payload : Preserves source h)
    (mem : Member ids height nodeX)
    (standing : Standing c m h source fb ids layout_ marks height nodeX)
    (inside : Interior c m h layout_ height nodeX) :
    Layer c m h source epoch fb ids layout_ height nodeX := by
  induction height with
  | zero =>
    rw [Cached] at cache
    refine ⟨mem.top,⟨cache.1,well_map cache.2 ?_,limit⟩,
      writable_more standing (mask_keep _ _)⟩
    intro e valid hit
    have below : e.1∈nodes 1 nodeX :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hit,List.mem_cons_self⟩)
    refine ⟨valid,?_,(range_ _ below).le⟩
    intro same
    exact (List.nodup_cons.mp nd).1 (List.mem_flatMap.mpr ⟨_,hit,by rw [←same];exact List.mem_cons_self⟩)
  | succ n ih =>
    rw [Standing] at standing
    rw [Interior] at inside
    have data := inside.2.1.data inside.1 payload limit mem design cache nd standing.2
    rw [Cached] at cache
    rw [Member] at mem
    rw [Layer]
    refine ⟨mem.1,cache.1,data,well_map cache.2 ?_⟩
    intro e valid hit
    exact ih valid (staged_child nd hit) (fun _ hi => range_ _ (nodes_below hit _ hi))
      (mem.2 _ hit) (standing.2 _ hit).standing (inside.2.2 _ hit)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
