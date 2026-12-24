module

public import DCH.Hull.ChartBucketRisePatchFitInterior
import Mathlib.Tactic

/-! Projecting away the parent envelope and sibling zones still leaves every selected child readable. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

variable {childItem : Sentinels.Symbolic.Item (Tier (height+1))}

theorem nodes_below (mem : childItem∈parent.2.dir.items) :
    ∀i∈nodes (height+1) childItem.data,i∈nodes (height+2) parent :=
  fun _ hi => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem,hi⟩)

theorem Zones_child
    (design : Zoning c m h source ids layout_ marks)
    (unique : (nodes (height+2) parent).Nodup)
    (mem : childItem∈parent.2.dir.items) (live : parent.1∈ids) :
    Disjoint (zone c layout_ marks parent.1) (branchZones c layout_ marks ids height childItem.data) := by
  apply Finset.disjoint_left.mpr
  intro i hit seen
  obtain ⟨j,hj,key⟩ := Finset.mem_biUnion.mp seen
  obtain ⟨key',below⟩ := Finset.mem_inter.mp hj
  have ne : parent.1≠j := fun eq => (List.nodup_cons.mp unique).1
    (List.mem_flatMap.mpr ⟨_,mem,eq ▸ List.mem_toFinset.mp below⟩)
  exact Finset.disjoint_left.mp (design.split _ live _ key' ne) hit key

theorem OffBranch.child
    (apart : OffBranch c ids layout_ marks A (height+1) parent)
    (design : Zoning c m h source ids layout_ marks)
    (unique : (nodes (height+2) parent).Nodup)
    (mem : childItem∈parent.2.dir.items) (live : parent.1∈ids) :
    OffBranch c ids layout_ marks (zone c layout_ marks parent.1∪A) height childItem.data :=
  ⟨Finset.union_subset (one_zone live) apart.covered,Finset.disjoint_union_left.mpr
    ⟨Zones_child design unique mem live,(apart.below (nodes_below mem)).off⟩⟩

theorem SymbolicPath.Clean.child
    (old : SymbolicPath.Clean epoch (height+1) parent)
    (mem : childItem∈parent.2.dir.items) :
    SymbolicPath.Clean epoch height childItem.data := by
  have prior_ := old.cached
  rw [Cached] at prior_
  have unique := old.unique
  rw [nodes] at unique
  obtain ⟨ls,rs,eq⟩ := List.append_of_mem mem
  rw [eq,List.flatMap_append,List.flatMap_cons] at unique
  exact ⟨well_item prior_.2 mem,(List.nodup_cons.mp unique).2.of_append_right.of_append_left,
    fun hi => old.fresh (nodes_below mem _ hi)⟩

theorem Zoning.source_
    (design : Zoning c m h source ids layout_ marks)
    (sub : A⊆zoneSet c layout_ marks ids)
    (prior_ : Preserves source h) :
    Preserves source (mask h A) :=
  fun _ _ rd => (lookup_mask _ (Finset.disjoint_right.mp (design.payload.mono_left sub)
    (Finmap.mem_of_lookup_eq_some rd))).trans (prior_ _ _ rd)

theorem Zoning.pointer
    (design : Zoning c m h source ids layout_ marks)
    (mem : i∈ids) : marker (mask h (images c m)) (layout_ i).descriptor=some (.ptr (marks i)) := by
  have free : (layout_ i).descriptor∉images c m :=
    Finset.disjoint_left.mp design.secondary ((one_zone mem)
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [Layout.mask]))))
  rw [Shield.marker,lookup_mask _ free]
  exact design.mark _ mem

theorem below_pane
    (h : Rows 6) (a : Layout) (p i : ℕ) (A B : Finset ℕ) :
    Preserves (mask (mask h (envelope a p i∪A)) B) (masked a p (mask h A) B) := by
  unfold masked
  rw [kept_eq,mask_union h A]
  have sub : A ∪ (a.mask p).toFinset ⊆ envelope a p i∪A :=
    Finset.union_subset Finset.subset_union_right
      (fun _ hit => Finset.mem_union_left _ (Finset.mem_insert_of_mem hit))
  exact hide (mask_subset sub h) _

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
