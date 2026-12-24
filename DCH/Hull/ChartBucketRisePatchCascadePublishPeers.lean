module

public import DCH.Hull.ChartBucketRisePatchCascadePublishUnchanged
import Mathlib.Tactic

/-! Preserve all sibling branches across one physical page replacement. -/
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

variable {E F : Finset ℕ}

theorem Member.expand (old : Member ids n v₀) (larger : ids⊆labels) : Member labels n v₀ := by
  induction n with
  | zero => exact larger old.top
  | succ n ih =>
    rw [Member] at old ⊢
    exact ⟨larger old.1,fun e he => ih (old.2 _ he)⟩

def Peers (c post P : Config) (m b' : Fleet) (own source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (A : Finset ℕ)
    (k : Rows 6) (labels : Finset ℕ) (layout' : ℕ→Layout) (marks' : ℕ→ℕ) :=
  ∀{n} {t : Tier (n+1)},OwnedTree c m own source epoch fb ids layout_ marks n t →
    BuiltIn c m own source fb ids layout_ marks n t →
    OffBranch c ids layout_ marks A n t →
    Member labels n t ∧ Scaffold post P b' k fb labels layout' marks' false n t

theorem Peers.through {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    (peers : Peers c post P m b' own source epoch fb ids layout_ marks A (mask h E) labels layout' marks')
    (step : Rewrite P h k labels labels' layout' layouts marks' numbers cut (labels.erase i))
    (larger : labels⊆labels')
    (mi : i∈ids)
    (block : c.page i∈A)
    (keep : Preserves (mask h E) (mask k F)) :
    Peers c post P m b' own source epoch fb ids layout_ marks A (mask k F) labels' layouts numbers := by
  intro n t old built apart
  obtain ⟨member,sc⟩ := peers old built apart
  refine ⟨member.expand larger,sc.transfer member step ?_ keep⟩
  intro j hit live
  refine Finset.mem_erase.mpr ⟨?_,live⟩
  rintro rfl
  exact Finset.disjoint_left.mp apart.off block (one_zone (Finset.mem_inter.mpr
    ⟨mi,List.mem_toFinset.mpr hit⟩) (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)))

theorem preserve_area
    (keep : Preserves (a.kept p h) k) (sub : (a.mask p).toFinset⊆A) :
    Preserves (mask h A) (mask k A) := by
  rw [kept_eq] at keep
  intro j r rd
  rw [mask_lookup] at rd ⊢
  split at rd
  · contradiction
  · rename_i off
    rw [ite_eq_right off]
    exact keep _ _ ((lookup_mask _ (fun hit => off (sub hit))).trans rd)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
