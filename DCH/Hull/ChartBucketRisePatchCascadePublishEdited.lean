module

public import DCH.Hull.ChartBucketRisePatchCascadePublishRewrite
import Mathlib.Tactic

/-! Establish the updated ownership and disjointness certificates for newly allocated pages and surviving regions. -/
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

variable (old : Ledger post P b b' h frame source ids layout_ marks)
    (supp : Hold post P b b' h frame source)
    (step : Rewrite P h k ids labels layout_ layout' marks marks' A remaining)

include old supp step
theorem Ledger.edited
    (new_ : ∀i∈labels,i∉remaining → FreshPage post P b b' h k A i (layout' i) (marks' i))
    (apart : ∀i∈labels,i∉remaining → ∀j∈labels,j∉remaining → i≠j →
      Disjoint (zone P layout' marks' i) (zone P layout' marks' j)) :
    Ledger post P b b' k frame source labels layout' marks' := by
  have rest := old.rest supp step.kept step.old step.avoid (old.secondary.mono_left step.subset)
  have clear (X) (live : X⊆h.keys) (free : Disjoint (zoneSet P layout_ marks ids) X) :
      Disjoint (zoneSet P layout' marks' labels) X := by
    apply Finset.disjoint_left.mpr
    intro p hit bad
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hit
    apply Finset.disjoint_right.mp free bad
    by_cases active : i∈remaining
    · rw [step.zone_eq active] at mem
      exact one_zone (step.old active) mem
    exact step.subset (step.confined _ hi active _ mem (live bad))
  have cross (i) (hi : i∈remaining) (j) (hj : j∈labels) (out : j∉remaining) :
      Disjoint (zone P layout' marks' i) (zone P layout' marks' j) := by
    rw [step.zone_eq hi]
    apply Finset.disjoint_left.mpr
    intro r hr mem
    exact Finset.disjoint_left.mp step.avoid (one_zone hi hr)
      (step.confined _ hj out _ mem (old.live (one_zone (step.old hi) hr)))
  refine ⟨?_,?_,?_,?_,?_,clear _ supp.active old.secondary,clear _ supp.keys_ old.payload,
    clear _ supp.caller old.caller⟩
  · intro i hi
    by_cases mem : i∈remaining
    · exact rest.active _ mem
    exact (new_ i hi mem).active
  · intro i hi
    by_cases mem : i∈remaining
    · rw [(step.same _ mem).1]
      exact rest.storage _ mem
    exact (new_ i hi mem).storage
  · intro i hi
    by_cases mem : i∈remaining
    · rw [(step.same _ mem).1]
      exact rest.private_ _ mem
    exact (new_ i hi mem).private_
  · intro i hi
    by_cases mem : i∈remaining
    · rw [(step.same _ mem).1,(step.same _ mem).2]
      exact rest.marker_ _ mem
    exact (new_ i hi mem).mark
  · intro i hi j hj ne
    by_cases mi : i∈remaining <;> by_cases mj : j∈remaining
    · rw [step.zone_eq mi,step.zone_eq mj]
      exact rest.split _ mi _ mj ne
    · exact cross _ mi _ hj mj
    · exact (cross _ mj _ hi mi).symm
    · exact apart _ hi mi _ hj mj ne

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
