module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCleaved
import Mathlib.Tactic

/-! An overflow at nonzero depth leaves both sibling storage regions disjoint and preserves every external row. -/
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

variable (cut_ : Cleaved c post b epoch fb x z o a r u v A l k' j p d hd ord nav ord' nav')
include cut_

theorem Cleaved.parts :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    (∀i∈L.mask (c.page z.1),i∉R.mask p) ∧
      Preserves (a.kept (c.page z.1) u.heap) (L.kept (c.page z.1) v.heap) ∧
      Preserves (a.kept (c.page z.1) u.heap) (R.kept p v.heap) := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  let full := spare (spare v.heap p d hd ord' nav') (c.page z.1) a.descriptor a.header ord nav
  have old := known cut_.prep cut_.made.fresh
  have away (i) (hit : i∈full.keys) : i∉pages L (c.page z.1) ∧ i∉pages R p := by
    unfold full at hit
    rw [spare_keys,spare_keys] at hit
    exact ⟨fun h => (Finset.mem_sdiff.mp hit).2 (List.mem_toFinset.mpr h),
      fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hit).1).2 (List.mem_toFinset.mpr h)⟩
  have both : cells L.children ++ cells R.children=cells (joined r j) := by
    rw [cells,cells,←List.map_append]
    exact congrArg (List.map _) (List.take_append_drop _ _)
  have safe (i) (hit : i∈(a.kept (c.page z.1) u.heap).keys) :
      i∉L.mask (c.page z.1) ∧ i∉R.mask p := by
    obtain ⟨lhs,rhs⟩ := away _ (Payload.kept cut_.made.twins.keep hit)
    have left := old.2 i hit
    rw [←both,List.mem_append,not_or] at left
    exact ⟨fun mem => (mask_iff.mp mem).elim lhs left.1,fun mem => (mask_iff.mp mem).elim rhs left.2⟩
  refine ⟨?_,fun _ _ rd => (L.outside _ _ (safe _ (Finmap.mem_of_lookup_eq_some rd)).1).trans
    (cut_.made.full _ _ rd),fun _ _ rd => (R.outside _ _ (safe _ (Finmap.mem_of_lookup_eq_some rd)).2).trans
    (cut_.made.full _ _ rd)⟩
  intro i hi hj
  rcases mask_iff.mp hi with pg|cl <;> rcases mask_iff.mp hj with pg'|cl'
  · have mem := live cut_.made.twins.outside i pg
    rw [spare_keys] at mem
    exact (Finset.mem_sdiff.mp mem).2 (List.mem_toFinset.mpr pg')
  · exact (away _ (cut_.made.exterior _ (both ▸ List.mem_append_right _ cl'))).1 pg
  · exact (away _ (cut_.made.exterior _ (both ▸ List.mem_append_left _ cl))).2 pg'
  · exact pieces old.1 _ i cl cl'

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
