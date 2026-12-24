module

public import DCH.Hull.ChartBucketRisePatchCascadePublishMutate
import Mathlib.Tactic

/-! Compatibility of the ultimate admission map with every old interior page. -/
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

structure Compat (c P : Config) (m b' : Fleet) (own : Rows 6) (ids labels : Finset ℕ) : Prop where
  tag : P.tag=c.tag
  addr : ∀i,c.active i → P.page i=c.page i
  slots : ∀i,c.active i → ∀j,Held (Arena.project own) (c.page i) 0 (.ptr j) →
    b' (c.page i)=m (c.page i)
  smaller : images P b'⊆images c m
  larger : ids⊆labels

theorem compat
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch after u.heap)
    (add : Admissions epoch page post b h requested P b' k)
    (roster : Roster ids labels events) :
    Compat c P m b' own ids labels := by
  refine ⟨add.same_tag.trans st_.growth_.tag,?_,?_,by rw [add.images_];exact st_.image,?_⟩
  · intro i hit
    exact (add.previous _ ((st_.growth_.active _).mpr (Or.inr hit))).trans (st_.growth_.address _ hit)
  · intro i hit j ptr
    have live := desk.valid.joint.allocated _ ((st_.growth_.active _).mpr (Or.inr hit))
    rw [st_.growth_.address _ hit] at live
    exact (named_slot add live).2.trans (st_.old_slot _ live j ptr)
  exact fun _ hit => (roster _).mpr (.inl hit)

theorem Compat.older
    (same : Compat c P m b' own ids labels)
    (old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent) :
    parent.1∈ids ∧ P.page parent.1=c.page parent.1 ∧ b' (c.page parent.1)=m (c.page parent.1) := by
  have layer := old.layout
  rw [Layer] at layer
  have display := old.stores
  rw [Standing] at display
  obtain ⟨f,pin,A,page_,_,houses,_⟩ := display.1
  obtain ⟨rt,rd⟩ := houses.face.page
  have active := layer.2.2.1.active
  refine ⟨layer.1,same.addr _ active,same.slots _ active rt ?_⟩
  rw [←page_]
  exact ⟨_,NavigationSpliceRepack.projected (mask_keep _ _) _ _ rd,rfl⟩

theorem stock_origin
    (stock : Stock c m fb h layout_ x epoch.tree.fresh barrier
      n₀ origin j changed_ remaining stack height finalTree final_)
    (old : OwnedTree c m own source epoch fb ids layout_ marks height finalTree)
    (clear : Leeway c ids layout_ marks x A height finalTree) :
    OwnedTree c m own source epoch fb ids layout_ marks n₀ origin ∧
      Leeway c ids layout_ marks x A n₀ origin := by
  induction stock with
  | root => exact ⟨old,clear⟩
  | up _ _ ih =>
    obtain ⟨tree_,free⟩ := ih old clear
    have layer := tree_.layout
    rw [Layer] at layer
    exact ⟨tree_.child (focus_item c x layer.2.2.2 []).1,free.2⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
