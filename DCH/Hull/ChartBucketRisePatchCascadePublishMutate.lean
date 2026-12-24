module

public import DCH.Hull.ChartBucketRisePatchCascadePublishDoubleClose
import Mathlib.Tactic

/-! During the compact phase only one page zone is mutated, with its marker and layout preserved. -/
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

theorem Ledger.mutate
    (ledger_ : Ledger post P b b' h frame source labels layouts numbers)
    (supp : Hold post P b b' h frame source)
    (mi : i∈labels)
    (change_ : Mutation h k A)
    (sub : A⊆zone P layouts numbers i)
    (storage : Storage k (P.page i) (b' (P.page i)) (layouts i))
    (mark : marker k (layouts i).descriptor=some (.ptr (numbers i))) :
    Hold post P b b' k frame source ∧ Ledger post P b b' k frame source labels layouts numbers := by
  have keep : Preserves (mask h A) k := by
    intro j row rd
    rw [mask_lookup] at rd
    split at rd
    · contradiction
    · rename_i off
      exact (change_.outside _ off).trans rd
  have avoid : Disjoint (zoneSet P layouts numbers (labels.erase i)) A := by
    apply Finset.disjoint_left.mpr
    intro r hr hit
    obtain ⟨j,hj,key⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨ne,live⟩ := Finset.mem_erase.mp hj
    exact Finset.disjoint_left.mp (ledger_.split _ live _ mi ne) key (sub hit)
  have inside := sub.trans (one_zone mi)
  have others := ledger_.rest supp keep (Finset.erase_subset ..) avoid (ledger_.secondary.mono_left inside)
  refine ⟨supp.through ledger_ inside keep,ledger_.active,?_,ledger_.private_,?_,ledger_.split,
    ledger_.secondary,ledger_.payload,ledger_.caller⟩
  · intro j hj
    by_cases eq : j=i
    · subst j;exact storage
    exact others.storage _ (Finset.mem_erase.mpr ⟨eq,hj⟩)
  · intro j hj
    by_cases eq : j=i
    · subst j;exact mark
    exact others.marker_ _ (Finset.mem_erase.mpr ⟨eq,hj⟩)

theorem Ledger.masked
    (ledger_ : Ledger post P b b' h ext source labels layouts numbers)
    (supp : Hold post P b b' h ext source)
    (pass : Preserves (mask h ext.keys) k)
    (small : frame.keys⊆ext.keys)
    (safe : Disjoint ext.keys (images post b)) :
    Ledger post P b b' k frame source labels layouts numbers := by
  have rest := ledger_.rest supp pass (Finset.Subset.refl _) ledger_.caller safe
  exact ⟨rest.active,rest.storage,rest.private_,rest.marker_,rest.split,rest.secondary,
    rest.payload,rest.caller.mono_right small⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
