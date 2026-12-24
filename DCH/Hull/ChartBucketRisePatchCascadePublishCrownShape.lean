module

public import DCH.Hull.ChartBucketRisePatchCascadePublishTopPage
import Mathlib.Tactic

/-! The newly installed pair is a valid top directory and has both child pointers in order. -/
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

variable (made : Crowned P fb u v A (key P P.page (height+1) lhs) (key P P.page (height+1) rhs)
    (P.page i) d hd cs ord nav)
include made

theorem crown_station
    (away : P.page i∉A) (sub : frame.keys∪images P b'⊆A) :
    Station P (mask (mask v.heap frame.keys) (images P b')) fb true (height+1)
      (Sentinels.Symbolic.pair i lhs rhs) (rootLayout d hd ord nav cs id) := by
  have room := (made.seed id).state
  have actual : Station P (mask v.heap A) fb true (height+1)
      (Sentinels.Symbolic.pair i lhs rhs) (rootLayout d hd ord nav cs id) := by
    refine Or.inr ⟨rfl,room,from_room room ?_⟩
    obtain ⟨rt,_,_,_,⟨_,rd,ptr⟩,_,stored,_⟩ := made.bound
    refine ⟨rt,⟨_,?_,ptr⟩,?_⟩
    · rw [mask_project]
      exact (lookup_mask _ away).trans rd
    · rw [mask_project]
      exact stored
  rw [mask_union]
  exact actual.more (mask_subset sub _)

theorem crown_metadata
    (ledger_ : Ledger post P b b' v.heap frame source labels layout' marks')
    (mem : Member labels (height+1) (Sentinels.Symbolic.pair i lhs rhs))
    (nd : (nodes (height+2) (Sentinels.Symbolic.pair i lhs rhs)).Nodup) :
    Metadata (mask v.heap frame.keys) P.page P.tag height (Sentinels.Symbolic.pair i lhs rhs)
      (rootLayout d hd ord nav cs id) := by
  obtain ⟨a,b,eq,left_,right_⟩ := made.built.order
  rw [Member] at mem
  have live (j) (hit : j∈labels) (n) (ptr : Held (Arena.project u.heap) (P.page j) 3 (.ptr n)) :
      Held (Arena.project (mask v.heap frame.keys)) (P.page j) 3 (.ptr n) := by
    have free : P.page j∉frame.keys :=
      Finset.disjoint_left.mp ledger_.caller
        (one_zone hit (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)))
    obtain ⟨row,rd,eq⟩ := ptr.mono (NavigationSpliceRepack.projected made.built.keep)
    exact ⟨row,by rw [mask_project,lookup_mask _ free];exact rd,eq⟩
  have h₁ := live lhs.1 (mem.2 _ List.mem_cons_self).top _ left_
  have h₂ := live rhs.1 (mem.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).top _ right_
  have both : Numeric.Pointers (Arena.project (mask v.heap frame.keys)) cs
      [key P P.page (height+1) lhs,key P P.page (height+1) rhs] := by
    rw [eq]
    exact .cons h₁ (.cons h₂ .nil)
  refine ⟨made.built.ordinary,made.built.history.trans (show 28≤4+6*(3*2+1) by decide),
    eq ▸ ?_,ledger_.distinct (fun _ hit => (mem.2 _ hit).top) nd both,both⟩
  exact rfl

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
