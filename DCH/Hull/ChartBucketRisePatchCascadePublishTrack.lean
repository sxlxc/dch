module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSides
import Mathlib.Tactic

/-! Associate the sibling pointers recorded by the machine with the ultimate registration map. -/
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

structure Readback (page : ℕ→ℕ) (requested : List ℕ) (c : Config) (h : Rows 6)
    (fb : Row) (w : Word) (events : List Sentinels.Symbolic.Event) : Prop where
  used : ∀i∈siblings events,i∈requested
  name : ∀{pg cursor},Raw pg c.tag h fb w cursor events → ∀i∈siblings events,page i=pg i

theorem Readback.extend
    (raw : Raw page c.tag k fb w ptr events)
    (uses : ∀i∈siblings events,i∈requested)
    (keep : Preserves h k) :
    Readback page requested c h fb w events :=
  ⟨uses,fun prior => same_siblings (prior.mono keep) raw⟩

theorem Readback.from_log
    (back : Readback page requested c k fb tail events)
    (raw : Raw pg c.tag k fb tail cursor events)
    (prior : Raw pg c.tag h fb w ptr events) :
    Readback page requested c h fb w events :=
  ⟨back.used,fun other i hi => (back.name raw i hi).trans (same_siblings other prior i hi)⟩

theorem Readback.split
    (back : Readback page requested c k fb tail (ev::events))
    (raw : Raw (Function.update pg ev.sibling p) c.tag k fb tail cursor (ev::events))
    (prior : Raw pg c.tag h fb w ptr events)
    (fresh_ : ev.sibling∉siblings events) :
    Readback page requested c h fb w events ∧ ev.sibling∈requested ∧ page ev.sibling=p := by
  have top : ev.sibling∈siblings (ev::events) := List.mem_cons_self
  have rest (i) (hi : i∈siblings events) : i∈siblings (ev::events) := List.mem_cons_of_mem _ hi
  refine ⟨⟨fun i hi => back.used i (rest _ hi),?_⟩,back.used _ top,?_⟩
  · intro q head other i hi
    have same := back.name raw i (rest _ hi)
    rw [Function.update_of_ne (show i≠ev.sibling from fun eq => fresh_ (eq ▸ hi))] at same
    exact same.trans (same_siblings other prior i hi)
  · rw [back.name raw _ top,Function.update_self]

def Roster (ids labels : Finset ℕ) (events : List Sentinels.Symbolic.Event) :=
  ∀i,i∈labels ↔ i∈ids ∨ i∈siblings events

theorem Roster.add
    (roster : Roster ids labels events) (ev : Sentinels.Symbolic.Event) :
    Roster ids (Insert.insert ev.sibling labels) (ev::events) := by
  intro i
  change _ ↔ i∈ids ∨ i∈ev.sibling::siblings events
  rw [Finset.mem_insert,roster i,List.mem_cons]
  tauto

theorem Roster.address
    (roster : Roster ids labels events)
    (st_ : Origin c post m b own epoch)
    (live : ∀i∈ids,c.active i)
    (back : Readback page requested c q fb w events)
    (add : Admissions epoch page post b h requested P b' k)
    (raw : Raw pg c.tag q fb w cursor events)
    (agree : Agree c epoch.tree.fresh pg) :
    ∀i∈labels,P.page i=pg i := by
  intro i hit
  rcases (roster i).mp hit with old|new_
  · have active := live _ old
    rw [agree _ (st_.limit _ active),add.previous _ ((st_.growth_.active _).mpr (Or.inr active)),
      st_.growth_.address _ active]
  exact (add.address _ (back.used _ new_)).trans (back.name raw _ new_)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
