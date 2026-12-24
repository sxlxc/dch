module

public import DCH.Hull.ChartBucketRisePatchCascadePublishInitial
import Mathlib.Tactic

/-! Transport old editable regions through a physical repair covering a disjoint part of the heap. -/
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

structure Hold (post P : Config) (b b' : Fleet) (heap frame source : Rows 6) : Prop where
  members : ∀i,P.active i → P.page i∈P.pages
  images_ : images P b'=images post b
  active : images post b⊆heap.keys
  caller : frame.keys⊆heap.keys
  keys_ : source.keys⊆heap.keys

theorem Hold.through (supp : Hold post P b b' h frame source)
    (old : Ledger post P b b' h frame source ids layout_ marks)
    (subset : A⊆zoneSet P layout_ marks ids)
    (keep : Preserves (mask h A) k) :
    Hold post P b b' k frame source := by
  have carry (X : Finset ℕ) (live : X⊆h.keys)
      (clear : Disjoint (zoneSet P layout_ marks ids) X) : X⊆k.keys := by
    intro i hi
    apply Payload.kept keep
    rw [mask_keys]
    exact Finset.mem_sdiff.mpr ⟨live hi,Finset.disjoint_right.mp (clear.mono_left subset) hi⟩
  exact ⟨supp.members,supp.images_,carry _ supp.active old.secondary,
    carry _ supp.caller old.caller,carry _ supp.keys_ old.payload⟩

theorem Ledger.live
    (old : Ledger post P b b' h frame source ids layout_ marks) :
    zoneSet P layout_ marks ids ⊆ h.keys := by
  intro i hi
  obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp hi
  exact envelope_live (old.storage _ hj) (old.marker_ _ hj) mem

theorem Ledger.rest
    (old : Ledger post P b b' h frame source ids layout_ marks)
    (supp : Hold post P b b' h frame source)
    (keep : Preserves (mask h A) k)
    (remaining_ : remaining⊆ids)
    (avoid : Disjoint (zoneSet P layout_ marks remaining) A)
    (free : Disjoint A (images post b)) :
    Ledger post P b b' k frame source remaining layout_ marks := by
  have sub := zoneSet_mono (c:=P) (layout_:=layout_) (marks:=marks) remaining_
  have preserved (i) (hi : i∈h.keys) (away : i∉A) : k.lookup i=h.lookup i := by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    exact (keep _ _ ((lookup_mask _ away).trans rd)).trans rd.symm
  have same (j) (hj : j∈remaining) (i) (hit : i∈zone P layout_ marks j) : k.lookup i=h.lookup i :=
    preserved _ (old.live (sub (one_zone hj hit))) (Finset.disjoint_left.mp avoid (one_zone hj hit))
  refine ⟨fun _ hi => old.active _ (remaining_ hi),?_,fun _ hi => old.private_ _ (remaining_ hi),?_,
    fun _ hi _ hj => old.split _ (remaining_ hi) _ (remaining_ hj),old.secondary.mono_left sub,
    old.payload.mono_left sub,old.caller.mono_left sub⟩
  · intro j hj
    apply (old.storage _ (remaining_ hj)).transport
    · exact fun _ hit => same _ hj _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
    · intro i hi
      have mem : i∈images post b := by
        rw [←supp.images_]
        exact Finset.mem_biUnion.mpr ⟨_,supp.members _ (old.active _ (remaining_ hj)),hi⟩
      exact preserved i (supp.active mem) (Finset.disjoint_right.mp free mem)
    · intro i ptr row rd
      obtain rfl := Word.ptr.inj (Option.some.inj (ptr.symm.trans (old.marker_ _ (remaining_ hj))))
      rw [Arena.project_lookup,same _ hj _ (Finset.mem_insert_self ..),←Arena.project_lookup]
      exact rd
  · intro j hj
    rw [marker,same _ hj _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [Layout.mask])))]
    exact old.marker_ _ (remaining_ hj)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
