module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCompactFinish
import Mathlib.Tactic

/-! The temporary records are disjoint from all referenced data, including empty secondary images. -/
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

variable {labels : Finset ℕ} {layout' : ℕ→Layout} {marks' : ℕ→ℕ}

variable {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    {E F B : Finset ℕ} {gr' : Carry.Results (height+1)}

variable {pg : ℕ→ℕ} {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
open Split.Log (Raw Region)

variable {idx' : ℕ} {ext : Rows 6} {R : Finset ℕ}

variable {aux : Rows 6} {yT : Tier (height+1)}

theorem prune
    (ledger_ : Ledger post P b b' u.heap ext source labels layouts numbers)
    (supp : Hold post P b b' u.heap ext source)
    (exact_ : trash.toFinset∪surround before frame=ext.keys)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (keys : Preserves source (visible u.heap trash A)) :
    ∃aux,Hold post P b b' (clean u.heap trash) aux source ∧
      Ledger post P b b' (clean u.heap trash) aux source labels layouts numbers ∧
      aux.keys=surround before frame ∧ Disjoint aux.keys (images post b) ∧
      Disjoint own.keys trash.toFinset := by
  let aux := mask ext trash.toFinset
  have sub : trash.toFinset⊆ext.keys := exact_ ▸ Finset.subset_union_left
  have small : aux.keys⊆ext.keys := Payload.kept (mask_keep _ _)
  have safe : Disjoint ext.keys (images post b) := by
    rw [←exact_]
    exact apart.mono_right (images_inside _ _)
  have live : images post b⊆(clean u.heap trash).keys := by
    rw [clean,mask_keys]
    intro i hit
    exact Finset.mem_sdiff.mpr ⟨supp.active hit,fun bad => Finset.disjoint_right.mp safe hit (sub bad)⟩
  have caller : aux.keys⊆(clean u.heap trash).keys := by
    unfold aux clean
    rw [mask_keys,mask_keys]
    exact Finset.sdiff_subset_sdiff supp.caller (Finset.Subset.refl _)
  have seen : source.keys⊆(clean u.heap trash).keys :=
    (Payload.kept keys).trans (Payload.kept (mask_subset Finset.subset_union_left _))
  have off : Disjoint (Insert.insert (fresh before.heap) before.heap.keys) trash.toFinset := by
    rw [same]
    exact Finset.disjoint_left.mpr (fun _ hit mem => (Finset.mem_sdiff.mp mem).2 hit)
  refine ⟨aux,⟨supp.members,supp.images_,live,caller,seen⟩,
    ledger_.masked supp (mask_subset sub _) small safe,?_,safe.mono_left small,?_⟩
  · have room : surround before frame⊆Insert.insert (fresh before.heap) before.heap.keys := by
      unfold surround
      apply Finset.insert_subset_insert
      rw [eq,Finmap.keys_union];exact Finset.subset_union_right
    rw [show aux=mask ext trash.toFinset from rfl,mask_keys,←exact_]
    apply Finset.Subset.antisymm
    · intro i hit
      obtain ⟨live,absent⟩ := Finset.mem_sdiff.mp hit
      exact (Finset.mem_union.mp live).resolve_left absent
    exact fun _ hit => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hit,Finset.disjoint_left.mp off (room hit)⟩
  · apply off.mono_left
    rw [eq,Finmap.keys_union]
    exact Finset.subset_union_left.trans (Finset.subset_insert ..)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
