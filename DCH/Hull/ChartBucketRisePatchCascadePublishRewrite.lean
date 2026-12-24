module

public import DCH.Hull.ChartBucketRisePatchCascadePublishHold
import Mathlib.Tactic

/-! Account for page edits by a finite set of changed rows. Both halves may reuse old cells or allocate fresh ones. -/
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

structure FreshPage (post P : Config) (b b' : Fleet) (h k : Rows 6)
    (A : Finset ℕ) (i : ℕ) (a : Layout) (j : ℕ) : Prop where
  active : P.active i
  storage : Storage k (P.page i) (b' (P.page i)) a
  private_ : Private post b (P.page i) a
  mark : marker k a.descriptor=some (.ptr j)
  confined : ∀r∈envelope a (P.page i) j,r∈h.keys → r∈A

structure Rewrite (P : Config) (h k : Rows 6) (ids labels : Finset ℕ)
    (layout_ layout' : ℕ→Layout) (marks marks' : ℕ→ℕ) (A remaining : Finset ℕ) : Prop where
  kept : Preserves (mask h A) k
  subset : A⊆zoneSet P layout_ marks ids
  old : remaining⊆ids
  avoid : Disjoint (zoneSet P layout_ marks remaining) A
  same : ∀i∈remaining,layout' i=layout_ i ∧ marks' i=marks i
  confined : ∀i∈labels,i∉remaining → ∀r∈zone P layout' marks' i,r∈h.keys → r∈A

theorem Rewrite.zone_eq
    (step : Rewrite P h k ids labels layout_ layout' marks marks' A remaining)
    (hi : i∈remaining) : zone P layout' marks' i=zone P layout_ marks i := by
  rw [zone,zone,(step.same _ hi).1,(step.same _ hi).2]

theorem Rewrite.retained
    (step : Rewrite P h k ids labels layout_ layout' marks marks' A remaining)
    (hi : i∈remaining) :
    Preserves (mask h (outsideZones P layout_ marks ids i))
      (mask k (outsideZones P layout' marks' labels i)) := by
  intro j v rd
  have live : j∈(mask h (outsideZones P layout_ marks ids i)).keys := Finmap.mem_of_lookup_eq_some rd
  rw [mask_keys] at live
  obtain ⟨present,off⟩ := Finset.mem_sdiff.mp live
  have diff (t) (mt : t∈ids) (ne : t≠i) (hit : j∈zone P layout_ marks t) : False :=
    off (one_zone (Finset.mem_erase.mpr ⟨ne,mt⟩) hit)
  have away : j∉A := by
    intro bad
    obtain ⟨t,mt,inside⟩ := Finset.mem_biUnion.mp (step.subset bad)
    by_cases eq : t=i
    · subst t;exact Finset.disjoint_left.mp step.avoid (one_zone hi inside) bad
    exact diff t mt eq inside
  have still : j∉outsideZones P layout' marks' labels i := by
    intro bad
    obtain ⟨t,mt,inside⟩ := Finset.mem_biUnion.mp bad
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp mt
    by_cases held : t∈remaining
    · rw [step.zone_eq held] at inside
      exact diff t (step.old held) ne inside
    exact away (step.confined _ mem held _ inside present)
  exact (lookup_mask _ still).trans
    (step.kept j v ((lookup_mask _ away).trans (mask_keep _ _ _ _ rd)))

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
