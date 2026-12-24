module

public import DCH.Hull.ChartBucketRisePatchCascadePublishScaffold
public import DCH.Hull.ChartBucketRisePatchTrioAssigned
import Mathlib.Tactic

/-! A single successful enrollment suffices for both routing and the next editable hierarchy. -/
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

theorem reopen_standing
    (old : Standing P b' k source fb ids layout_ marks n v₀)
    (j : ℕ) : Standing (reopen P j) b' k source fb ids layout_ marks n v₀ := by
  cases n with
  | zero => exact writable_reopen old j
  | succ n =>
    rw [Standing] at old ⊢
    exact ⟨old.1,fun e he => (old.2 _ he).reopen_at j⟩

structure Arrangement (post P : Config) (b b' : Fleet) (h frame source : Rows 6) (fb : Row)
    (requested : List ℕ) (n : ℕ) (t : Tier (n+1)) (ids : Finset ℕ)
    (layout_ : ℕ→Layout) (marks : ℕ→ℕ) : Prop where
  ledger : Ledger post P b b' h frame source ids layout_ marks
  listed : ∀i∈requested,i∈ids
  internal : Member ids n t
  exact_ : Assigned ids n t
  scaffold : Scaffold post P b' (mask h frame.keys) fb ids layout_ marks true n t

theorem Arrangement.stored
    (arr : Arrangement post P b b' h frame source fb requested n v₀ ids layout_ marks)
    (add : Admissions epoch page post b h requested P b' k)
    (joint : Joint P.registry P.extra P.pages P.page P.point (mask k frame.keys) db.links b')
    (pub : Public P (mask k frame.keys))
    (link : ∀i,P.active i → LinkedHead P (mask k frame.keys) i)
    (payload : Preserves source (mask k frame.keys))
    (root_ : out.tree.root=.live (n+1) v₀)
    (cache : Cached out.tree.extents (n+1) v₀)
    (nd : (nodes (n+1) v₀).Nodup)
    (range_ : ∀i∈nodes (n+1) v₀,i<out.tree.fresh)
    (covers : ∀i,P.active i → i∈nodes (n+1) v₀) :
    StoredTree (reopen P v₀.1) b' (mask k frame.keys) source out fb ids layout_ marks n v₀ := by
  obtain ⟨design,reserved⟩ := arr.ledger.registered add arr.listed joint
  have rel := Transfer.admitted add link
  obtain ⟨inside,standing,_⟩ := arr.scaffold.ready arr.internal cache rel joint link payload design reserved
  have limit (i) (hi : P.active i) := range_ _ (covers _ hi)
  have layer := levels cache nd range_ limit design payload arr.internal standing inside
  refine ⟨⟨root_,rfl,layer.reopen_at _,?_,limit,pub⟩,design.reopen_at _,reopen_standing standing _,?_⟩
  · intro i mi j mj ne r hit bad
    exact Finset.disjoint_left.mp (design.split i mi j mj ne)
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr bad))
  · rw [root_];exact covers

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
