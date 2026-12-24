module

public import DCH.Hull.ChartBucketRisePatchCascadePublishStorage
import Mathlib.Tactic

/-! The old source is visible from either half even when the other half, including its marker, is hidden. -/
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

variable {peer mr : ℕ} {E : Finset ℕ}

theorem screen_peer
    (phys : Storage h peer slot R) (ptr : marker h R.descriptor=some (.ptr mr))
    (ne : p≠peer)
    (clear : ∀e∈PageCollectMachine.items (store post z).dir,Locate.addr post 0 e.data≠peer)
    (look : Screened (Locate.addr post 0) f fb post.tag h (A∪(cells R.children).toFinset)
      peer R.descriptor p (store post z)) :
    Screen (Locate.addr post 0) f fb post.tag (Arena.project (mask h (A∪envelope R peer mr)))
      p (store post z) := by
  have raw := look (NavigationSpliceRepack.lift phys.contents (localKept _ _))
  rw [around] at raw
  let B := A∪(R.mask peer).toFinset
  have same : (A∪(cells R.children).toFinset)∪(pages R peer).toFinset=B := by
    ext i
    simp only [B,Finset.mem_union,List.mem_toFinset,mask_iff]
    tauto
  unfold pages at same
  rw [same] at raw
  have pass : ExceptMarker (mask h B) (mask (mask h B) {mr}) peer := except_mask phys ptr (mask_keep _ _)
  have next := raw.except pass.project ne clear
  have eq : B∪{mr}=A∪envelope R peer mr := by
    ext i
    simp only [B,envelope,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [mask_union,eq] at next
  exact next

theorem aligned_peer
    (phys : Storage h peer slot R) (ptr : marker h R.descriptor=some (.ptr mr))
    (prior : Preserves q (L.kept p h))
    (adjacent : Preserves q (R.kept peer h))
    (rows : Aligned post (mask q A) fb z L)
    (keep : Preserves (mask h (A∪envelope R peer mr)) (mask k E)) :
    Aligned post (masked L p k E) fb z L := by
  have pass : Preserves (mask q A) (masked L p h ∅) := by
    rw [masked,mask_empty]
    exact fun _ _ rd => prior _ _ (mask_keep _ _ _ _ rd)
  have clear (i) (hit : i∈(mask q A).keys) : i∉A∪(R.mask peer).toFinset := by
    rw [mask_keys] at hit
    obtain ⟨live,away⟩ := Finset.mem_sdiff.mp hit
    exact fun bad => (Finset.mem_union.mp bad).elim away
      (fun ho => off (Payload.kept adjacent live) (List.mem_toFinset.mp ho))
  have safe := ExceptMarker.interior pass phys ptr clear
  have matched := safe.aligned rows (fun _ _ seat => by
    obtain ⟨_,rd,_⟩ := seat.page
    intro eq
    exact clear _ (Finmap.mem_of_lookup_eq_some rd) (Finset.mem_union_right _
      (List.mem_toFinset.mpr (by rw [eq];exact List.mem_cons_self))))
  rw [masked,mask_empty] at matched
  rw [Aligned,←kept_mask]
  exact move matched (L.mono p keep)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
