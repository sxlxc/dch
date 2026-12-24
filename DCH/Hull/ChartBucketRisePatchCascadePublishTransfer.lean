module

public import DCH.Hull.ChartBucketRisePatchCascadePublishEdited
import Mathlib.Tactic

/-! A disjoint ancestor edit preserves the standing data of a lower branch, including its isolated bottom pages. -/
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

variable {E F : Finset ℕ} {top : Bool}

theorem Bottom.more
    (old : Bottom post P h E fb z a) (keep : Preserves h k) :
    Bottom post P k E fb z a := by
  obtain ⟨f,view_,kids⟩ := old.seen
  have saved : Preserves (mask h E) (mask k E) := hide keep _
  refine ⟨old.ordinary,old.history,old.length,old.distinct,move old.rows
    (hide (a.mono _ keep) _),f,view_.more (NavigationSpliceRepack.projected saved),?_⟩
  intro e mem
  obtain ⟨y,eq,seat⟩ := kids e mem
  exact ⟨y,eq,seat.mono saved⟩

theorem Station.more
    (old : Station P h fb top n v₀ a) (keep : Preserves h k) :
    Station P k fb top n v₀ a := by
  rcases old with view_|⟨eq,room,portal⟩
  · exact .inl (view_.more keep)
  have projected := NavigationSpliceRepack.projected keep
  exact .inr ⟨eq,room.mono projected,portal.read.mono projected,
    fun kept => portal.dir (fun _ _ rd => kept _ _ (projected _ _ rd))⟩

theorem combine_masks {B : Finset ℕ}
    (first_ : Preserves (mask h E) (mask k F))
    (second_ : Preserves (mask h A) (mask k B)) :
    Preserves (mask (mask h E) A) (mask (mask k F) B) := by
  intro i row rd
  have both : (mask k B).lookup i=some row := second_ _ _ (by
    rw [mask_lookup] at rd ⊢
    split at rd
    · contradiction
    · rename_i off
      rw [ite_eq_right off];exact mask_keep _ _ _ _ rd)
  have free : i∉B := by
    intro bad
    rw [mask_lookup,ite_eq_left bad] at both
    contradiction
  exact (lookup_mask _ free).trans (first_ _ _ (mask_keep _ _ _ _ rd))

theorem Scaffold.transfer
    (sc : Scaffold post P b' (mask h E) fb ids layout_ marks top height nodeX)
    (mem : Member ids height nodeX)
    (step : Rewrite P h k ids labels layout_ layout' marks marks' A remaining)
    (away : ∀i∈nodes (height+1) nodeX,i∈ids → i∈remaining)
    (keep : Preserves (mask h E) (mask k F)) :
    Scaffold post P b' (mask k F) fb labels layout' marks' top height nodeX := by
  induction height generalizing top with
  | zero =>
    have entry := away _ List.mem_cons_self mem.top
    rw [Scaffold,(step.same _ entry).1]
    exact Bottom.more sc (combine_masks keep (step.retained entry))
  | succ n ih =>
    have entry := away _ List.mem_cons_self mem.top
    rw [Scaffold] at sc ⊢
    rw [Member] at mem
    rw [(step.same _ entry).1]
    have counts_ := sc.1
    refine ⟨⟨counts_.ordinary,counts_.history,counts_.length,counts_.distinct,
      counts_.pointers.imp (fun _ _ read => read.mono (NavigationSpliceRepack.projected keep))⟩,
      sc.2.1.more (hide keep _),?_⟩
    intro e he
    exact ih (sc.2.2 _ he) (mem.2 _ he) (fun _ hit => away _ (nodes_below he _ hit))

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
