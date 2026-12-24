module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCompat
import Mathlib.Tactic

/-! A compact parent edit touches only the old page zone and keeps the same marker. -/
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

theorem compact_write
    (compat_ : Compat c P m b' own ids labels)
    (old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent)
    (upper : ∀i∈ids,c.page i∈remaining → layouts i=layout_ i ∧ numbers i=marks i)
    (ledger_ : Ledger post P b b' (clean u.heap trash) ext source labels layouts numbers)
    (supp : Hold post P b b' (clean u.heap trash) ext source)
    (panel : Backed c m fb h x height parent (layout_ parent.1) f_ pin_ A src_ changed_ remaining above barrier)
    (start_ : Forward c fb h c.page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u)
    (done : PublishedOne c c m fb u v trash stack c.page x height parent (layout_ parent.1) f_ pin_ A
      (Carry.slot (region (clean u.heap trash) (remaining∪excluded c m barrier)))
      (region (clean u.heap trash) (remaining∪excluded c m barrier)) (key c c.page (height+1) child_))
    :
    layouts parent.1=layout_ parent.1 ∧
    Hold post P b b' (clean v.heap trash) ext source ∧
    Ledger post P b b' (clean v.heap trash) ext source labels layouts numbers := by
  obtain ⟨mi,addr,slot_⟩ := compat_.older old
  have tab := (upper _ mi (by
    rw [←panel.current.page_]
    exact panel.covers (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)))).1
  have live := compat_.larger mi
  have initial := ledger_.marker_ _ live
  rw [tab] at initial
  have previous := panel.current.houses
  have off_ := panel.current.protect (layout_ parent.1).descriptor (by simp [Layout.mask])
  rw [Shield.marker,start_.effect.outside _ off_] at initial
  have eq := Word.ptr.inj (Option.some.inj (previous.mark.symm.trans initial))
  refine ⟨tab,ledger_.mutate supp live done.effect ?_ ?_ ?_⟩
  · rw [zone,tab,addr,←eq,←panel.current.page_]
    apply Finset.Subset.trans _ (previous.covers panel.member)
    exact Finset.union_subset Finset.subset_union_right (Finset.subset_union_left.trans Finset.subset_union_left)
  · rw [tab,addr,slot_,←panel.current.page_]
    exact done.reserved.physical
  · obtain ⟨_,_,_,held⟩ := done.output
    rw [tab,←eq]
    exact held.mark

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
