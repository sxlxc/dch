module

public import DCH.Hull.ChartBucketRisePatchCascadePublishBirth
import Mathlib.Tactic

/-! Each cell points to the unique child descriptor in the ledger. Distinct pointers follow from the disjoint placement and symbolic node uniqueness. -/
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

variable {xs : List (Sentinels.Symbolic.Item (Tier (height+1)))}

theorem child_labels
    (nd : (xs.flatMap (fun e => nodes (height+1) e.data)).Nodup) :
    (xs.map (fun e => e.data.1)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd.2.1⟩
    intro bad
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp bad
    exact nd.2.2 _ List.mem_cons_self _
      (List.mem_flatMap.mpr ⟨_,mem,List.mem_cons_self⟩) eq.symm

variable (ledger_ : Ledger post P b b' h frame source ids layout_ marks)
include ledger_

theorem Ledger.descriptor (mem : i∈ids) :
    Held (Arena.project h) (P.page i) 3 (.ptr (layout_ i).descriptor) := by
  have phys := (ledger_.storage i mem).contents.tip.field
  obtain ⟨_,rd,val⟩ := phys
  exact ⟨_,LeafPage.data (localKept _ _ _ _ (localKept _ _ _ _ rd)),val⟩

theorem Ledger.injective (mi : i∈ids) (mj : j∈ids)
    (eq : (layout_ i).descriptor=(layout_ j).descriptor) : i=j := by
  by_contra ne
  have same (r) : (layout_ r).descriptor∈zone P layout_ marks r :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [Layout.mask]))
  have first_ := same i
  rw [eq] at first_
  exact Finset.disjoint_left.mp (ledger_.split i mi j mj ne) first_ (same j)

theorem Ledger.labels
    (mem : ∀e∈xs,e.data.1∈ids)
    (links : Numeric.Pointers (Arena.project h) cs (xs.map (Item.named P.tag (location P.page (height+1))))) :
    cs.map Cell.descriptor=(xs.map (fun e => e.data.1)).map (fun i => (layout_ i).descriptor) := by
  induction xs generalizing cs with
  | nil =>
    cases links
    rfl
  | cons e es ih =>
    rw [List.map_cons] at links
    cases links with
    | cons head tail =>
      have eq := Word.ptr.inj (Carry.field_unique head (ledger_.descriptor (mem _ List.mem_cons_self)))
      simp only [List.map_cons,eq,ih (fun _ hit => mem _ (List.mem_cons_of_mem _ hit)) tail]
      rfl

theorem Ledger.distinct
    (mem : ∀e∈parent.2.dir.items,e.data.1∈ids)
    (nd : (nodes (height+2) parent).Nodup)
    (links : Numeric.Pointers (Arena.project (mask h A)) cs
      (PageCollectMachine.items (namedStore P P.page (height+1) parent).dir)) :
    (cs.map Cell.descriptor).Nodup := by
  simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,SymbolicPath.named_items] at links
  rw [ledger_.labels mem (links.imp (fun _ _ read => read.mono (NavigationSpliceRepack.projected (mask_keep _ _))))]
  have nd' := child_labels (xs:=parent.2.dir.items) (List.nodup_cons.mp nd).2
  apply nd'.map_on
  intro i hi j hj eq
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp hi
  obtain ⟨f,mf,rfl⟩ := List.mem_map.mp hj
  exact ledger_.injective (mem _ me) (mem _ mf) eq

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
