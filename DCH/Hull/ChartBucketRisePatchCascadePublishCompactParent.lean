module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCompactWrite
import Mathlib.Tactic

/-! Reassemble an unchanged-capacity parent around its returned subtree and all original siblings. -/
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

theorem compact_parent
    (compat_ : Compat c P m b' own ids labels)
    (old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent)
    (clear : Leeway c ids layout_ marks x A (height+1) parent)
    (tab : layouts parent.1=layout_ parent.1)
    (same : (Carry.child c x (height+1) parent).1=child_.1)
    (made : Racked c m k fb height (updatedParent c x height parent child_) (layout_ parent.1))
    (ptr : Pointers c own k)
    (payload : Preserves source k)
    (others : Peers c post P m b' own source epoch fb ids layout_ marks A k labels layouts numbers)
    (below : Shape post P b' k fb labels layouts numbers height child_) :
    Shape post P b' k fb labels layouts numbers (height+1) (updatedParent c x height parent child_) := by
  let out := updatedParent c x height parent child_
  have layer := old.layout
  rw [Layer] at layer
  rw [Leeway] at clear
  obtain ⟨_,prev,_,rest⟩ := SymbolicPath.contexts_nodes c x (parent:=parent) layer.2.2.2 child_
  have dis := (List.nodup_cons.mp (prev.nodup_iff.mp old.clean.unique)).2.disjoint
  have kids (e) (he : e∈out.2.dir.items) : Shape post P b' k fb labels layouts numbers height e.data := by
    rcases rest _ he with rfl|⟨hit,belongs⟩
    · exact below
    have ne : e.data.1≠(Carry.child c x (height+1) parent).1 :=
      fun eq => dis List.mem_cons_self (eq ▸ belongs _ List.mem_cons_self)
    obtain ⟨member,sc⟩ := others (old.child hit) (old.stored_child hit) (clear.1 _ hit ne)
    exact ⟨member,fun _ => sc⟩
  have data := made.data layer.2.2.1 same ptr payload
  have name := names_active data.young (page:=P.page) (fun i _ => compat_.addr i)
  have eq : namedStore P P.page (height+1) out=namedStore c c.page (height+1) out := by
    simp only [out,namedStore,Sentinels.Symbolic.RecordKeys.Store.named,compat_.tag,name]
  have keep := NavigationSpliceRepack.projected (mask_subset compat_.smaller k)
  refine ⟨⟨compat_.larger layer.1,fun _ hit => (kids _ hit).mem⟩,?_⟩
  intro nd
  rw [Scaffold,show layouts (updatedParent c x height parent child_).1=layout_ parent.1 from tab]
  refine ⟨⟨data.ordinary,data.history,data.length,data.distinct,?_⟩,.inl ?_,
    fun _ hit => (kids _ hit).sc (staged_child nd hit)⟩
  · rw [compat_.tag,name]
    exact (data.children c.page (fun _ _ => rfl)).imp (fun _ _ edge => edge.1)
  · rw [compat_.tag,compat_.addr _ data.active,eq]
    exact ⟨made.room.mono keep,.inl (made.mounted.more keep)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
