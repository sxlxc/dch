module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLevels
import Mathlib.Tactic

/-! Page ownership before registration. All directory images, caller rows and canonical source rows lie outside writable envelopes. -/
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

structure Ledger (post P : Config) (b b' : Fleet) (heap frame source : Rows 6)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) : Prop where
  active : ∀i∈ids,P.active i
  storage : ∀i∈ids,Storage heap (P.page i) (b' (P.page i)) (layout_ i)
  private_ : ∀i∈ids,Private post b (P.page i) (layout_ i)
  marker_ : ∀i∈ids,marker heap (layout_ i).descriptor=some (.ptr (marks i))
  split : ∀i∈ids,∀j∈ids,i≠j → Disjoint (zone P layout_ marks i) (zone P layout_ marks j)
  secondary : Disjoint (zoneSet P layout_ marks ids) (images post b)
  payload : Disjoint (zoneSet P layout_ marks ids) source.keys
  caller : Disjoint (zoneSet P layout_ marks ids) frame.keys

theorem Ledger.separated
    (old : Ledger post P b b' h frame source ids layout_ marks)
    (hi : i∈ids) (hj : j∈ids) (ne : P.page j≠P.page i) :
    P.page j∉(layout_ i).mask (P.page i) ∧
      (b' (P.page j)).header∉(layout_ i).mask (P.page i) := by
  have dis := Finset.disjoint_left.mp (old.split _ hi _ hj (fun eq => ne (eq ▸ rfl)))
  rw [←(old.storage _ hj).header]
  have unique (r) (mem : r∈(layout_ j).mask (P.page j)) : r∉(layout_ i).mask (P.page i) :=
    fun hit => dis (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr mem))
  exact ⟨unique _ List.mem_cons_self,unique _ (by simp [Layout.mask])⟩

theorem projected_marker (old : marker h d=some (.ptr i))
    (keep : Kept (Arena.project h) (Arena.project k)) : marker k d=some (.ptr i) := by
  rw [marker] at old ⊢
  obtain ⟨_,rd,eq⟩ := Option.map_eq_some_iff.mp old
  obtain ⟨v,hit,same⟩ := LeafPage.Numeric.physical (keep _ _ (LeafPage.data rd))
  rw [hit,Option.map_some]
  exact congrArg some ((congrFun same 2).trans eq)

theorem reserved_after
    (old : Ledger post P b b' h frame source ids layout_ marks)
    (same : images P b'=images post b)
    (kept : Kept (Arena.project h) (Arena.project k))
    (joint : Joint P.registry P.extra P.pages P.page P.point (mask k frame.keys) db.links b')
    (rows : ∀i∈ids,Storage k (P.page i) (b' (P.page i)) (layout_ i) ∧
      Private P b' (P.page i) (layout_ i)) :
    Zoning P b' (mask k frame.keys) source ids layout_ marks ∧
      ∀i∈ids,Reserved P b' (mask k frame.keys) (P.page i) (layout_ i) := by
  have entry (i) (hit : i∈ids) := projected_marker (old.marker_ _ hit) kept
  have outside (i) (hit : i∈ids) (j) (mem : j∈(layout_ i).mask (P.page i)) : j∉frame.keys :=
    Finset.disjoint_left.mp old.caller
      (one_zone hit (Finset.mem_insert_of_mem (List.mem_toFinset.mpr mem)))
  have marker_ (i) (hit : i∈ids) :
      marker (mask k frame.keys) (layout_ i).descriptor=some (.ptr (marks i)) := by
    rw [marker,lookup_mask _ (outside _ hit _ (by simp [Layout.mask]))]
    exact entry _ hit
  have reserve (i) (hit : i∈ids) : Reserved P b' (mask k frame.keys) (P.page i) (layout_ i) := by
    have member := joint.allocated _ (old.active i hit)
    refine ⟨(rows _ hit).1.restrict (outside _ hit) ?_ ?_,(rows _ hit).2,?_⟩
    · intro j mem
      have inside : j∈images P b' := Finset.mem_biUnion.mpr ⟨_,member,mem⟩
      have live := joint.live (images_inside _ _ inside)
      rw [mask_keys] at live
      exact (Finset.mem_sdiff.mp live).2
    · intro j found
      obtain rfl := Word.ptr.inj (Option.some.inj (found.symm.trans (entry _ hit)))
      exact Finset.disjoint_left.mp old.caller (one_zone hit (Finset.mem_insert_self ..))
    · intro j found
      obtain rfl := Word.ptr.inj (Option.some.inj (found.symm.trans (marker_ _ hit)))
      rw [same]
      exact Finset.disjoint_left.mp old.secondary (one_zone hit (Finset.mem_insert_self ..))
  refine ⟨⟨old.active,marker_,?_,old.split,same.symm ▸ old.secondary,old.payload⟩,reserve⟩
  intro j mem
  obtain ⟨i,hit,inside⟩ := Finset.mem_biUnion.mp mem
  exact envelope_live (reserve i hit).physical (marker_ _ hit) inside

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
