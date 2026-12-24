module

public import DCH.Hull.ChartBucketRisePatchCascadePublishHalves
import Mathlib.Tactic

/-! The two bottom siblings have disjoint writable envelopes, including the distinct marker records. -/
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

theorem Cleaved.storage :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    Storage v.heap (c.page z.1) (b (c.page z.1)) L ∧ Storage v.heap p (Enrol.start hd) R := by
  have split_ := cut_.made.split_
  refine ⟨⟨?_,split_.leftChildren,split_.left.head,cut_.reserved.physical.header⟩,
    ⟨?_,split_.rightChildren,split_.right.head,rfl⟩⟩
  · apply addresses split_.left.resident split_.leftChildren
    · intro i hi
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hi
      have exterior := cut_.made.exterior _ (List.mem_map_of_mem (List.mem_of_mem_take hm))
      rw [spare_keys,spare_keys] at exterior
      rw [spare_keys]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp exterior).1).1,
        (Finset.mem_sdiff.mp exterior).2⟩
    · intro i hi cell
      exact off (Payload.kept cut_.parts.2.1 (image_kept cut_.reserved.physical.contents cell))
        (mask_iff.mpr (Or.inr hi))
  · apply addresses split_.right.resident split_.rightChildren
    · intro i hi
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hi
      have exterior := cut_.made.exterior _ (List.mem_map_of_mem (List.mem_of_mem_drop hm))
      rw [spare_keys] at exterior
      exact (Finset.mem_sdiff.mp exterior).1
    · exact fun i _ => Finset.notMem_empty _

theorem Cleaved.markers :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    ∃ml mr,marker u.heap a.descriptor=some (.ptr ml) ∧
      marker v.heap a.descriptor=some (.ptr ml) ∧
      marker v.heap d=some (.ptr mr) ∧
      mr∉(a.kept (c.page z.1) u.heap).keys ∧
      Disjoint (envelope L (c.page z.1) ml) (envelope R p mr) := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  obtain ⟨ml,low,live⟩ := marking cut_.reserved.physical.contents
  have phys := cut_.storage.2.contents
  obtain ⟨mr,high,_⟩ := marking phys
  obtain ⟨new_,free⟩ := cut_.made.twins.fresh mr high
  obtain ⟨apart,_,right_⟩ := cut_.parts
  refine ⟨ml,mr,low,cut_.made.mark.trans low,high,new_,Finset.disjoint_left.mpr ?_⟩
  intro i hi hit
  rcases Finset.mem_insert.mp hi with eq|seen
  · subst i
    rcases Finset.mem_insert.mp hit with eq|hit
    · exact new_ (eq ▸ live)
    exact off (Payload.kept right_ live) (List.mem_toFinset.mp hit)
  have mem : i∈L.mask (c.page z.1) := List.mem_toFinset.mp seen
  rcases Finset.mem_insert.mp hit with eq|hit
  · subst i
    exact (mask_iff.mp mem).elim free (marker_off_cells phys high cut_.made.split_.leftChildren.chain)
  exact apart _ mem (List.mem_toFinset.mp hit)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
