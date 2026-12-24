module

public import DCH.Hull.ChartBucketRisePatchCascadePublishInstall
import Mathlib.Tactic

/-! Dropping the temporary records leaves intact page zones, frame, source and images. -/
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

theorem drain_ledger
    (ledger_ : Ledger post P b b' u.heap ext source labels layout' marks')
    (supp : Hold post P b b' u.heap ext source)
    (exact_ : trash.toFinset∪surround before frame=ext.keys)
    (desk : Desk post b epoch after u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (tidy : Drained u v trash (fresh before.heap))
    (keys : Preserves source (mask v.heap (frame.keys∪images c m))) :
    post.area b⊆v.heap.keys ∧ Hold post P b b' v.heap frame source ∧
      Ledger post P b b' v.heap frame source labels layout' marks' ∧
      Preserves (mask u.heap ext.keys) (mask v.heap frame.keys) := by
  have frame_ : frame.keys⊆ext.keys := by
    rw [←exact_]
    exact (Finset.subset_insert ..).trans Finset.subset_union_right
  have caller : frame.keys⊆v.heap.keys := by
    intro j hj
    have mem := supp.caller (frame_ hj)
    have earlier : j∈before.heap.keys := by
      rw [eq,Finmap.keys_union];exact Finset.mem_union_right _ hj
    have away : j∉trash.toFinset := by
      rw [same]
      exact fun hit => (Finset.mem_sdiff.mp hit).2 (Finset.mem_insert_of_mem earlier)
    have non : j≠fresh before.heap := fun bad => fresh_free _ (bad ▸ earlier)
    rw [tidy.heap,Finmap.keys_erase,clean,mask_keys]
    exact Finset.mem_erase.mpr ⟨non,Finset.mem_sdiff.mpr ⟨mem,away⟩⟩
  have pass := tidy.surround before frame
  rw [clean,mask_union,exact_] at pass
  rw [exact_] at apart
  have unmasked : Preserves (mask u.heap ext.keys) v.heap := fun _ _ rd => mask_keep _ _ _ _ (pass _ _ rd)
  have live : post.area b⊆v.heap.keys := by
    intro i hit
    apply Payload.kept unmasked
    rw [mask_keys]
    exact Finset.mem_sdiff.mpr ⟨desk.valid.joint.live hit,Finset.disjoint_right.mp apart hit⟩
  have images_ : images post b⊆post.area b := images_inside _ _
  have now := ledger_.rest supp unmasked (Finset.Subset.refl _) ledger_.caller (apart.mono_right images_)
  exact ⟨live,⟨supp.members,supp.images_,images_.trans live,caller,
    (Payload.kept keys).trans (Payload.kept (mask_keep _ _))⟩,
    ⟨now.active,now.storage,now.private_,now.marker_,now.split,now.secondary,now.payload,
      now.caller.mono_right frame_⟩,pass⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
