module

public import DCH.Hull.ChartBucketRisePatchCascadePublishTransfer
import Mathlib.Tactic

/-! Repacking and division cannot place the new pages over an older foreign allocation. -/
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

variable {mr : ℕ}
variable (old : Ledger post P b b' h frame source ids layout_ marks)
    (mi : i∈ids)
    (occupied : post.area b⊆h.keys)

theorem confine
    (keep : Preserves (a.kept p h) (R.kept j k))
    (mem : d∈R.mask j) (live : d∈h.keys) : d∈a.mask p := by
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  by_contra bad
  have prev := (a.outside p h bad).trans rd
  exact off (Finmap.mem_of_lookup_eq_some (keep _ _ prev)) mem

include old mi occupied
theorem Ledger.repaint
    (keep : Preserves ((layout_ i).kept (P.page i) h) (L.kept (P.page i) k))
    (ptr : marker k L.descriptor=some (.ptr (marks i)))
    (stored : Storage k (P.page i) (b' (P.page i)) L) :
    FreshPage post P b b' h k (zone P layout_ marks i) i L (marks i) := by
  have same := stored.header.trans (old.storage _ mi).header.symm
  refine ⟨old.active _ mi,stored,?_,ptr,?_⟩
  · intro r hr ne nh hit
    rw [same] at nh
    exact old.private_ i mi r hr ne nh (confine keep hit (occupied hr))
  · intro r hr live
    rcases Finset.mem_insert.mp hr with eq|hit
    · exact Finset.mem_insert.mpr (Or.inl eq)
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (confine keep (List.mem_toFinset.mp hit) live))

theorem Ledger.new_page
    (left : Storage k (P.page i) (b' (P.page i)) L)
    (keep : Preserves ((layout_ i).kept (P.page i) h) (R.kept (P.page j) k))
    (ptr : marker k R.descriptor=some (.ptr mr))
    (active : P.active j)
    (stored : Storage k (P.page j) (b' (P.page j)) R)
    (fresh : mr∉((layout_ i).kept (P.page i) h).keys)
    (clear : Disjoint (envelope L (P.page i) (marks i)) (envelope R (P.page j) mr)) :
    FreshPage post P b b' h k (zone P layout_ marks i) j R mr := by
  have same := left.header.trans (old.storage _ mi).header.symm
  refine ⟨active,stored,?_,ptr,?_⟩
  · intro r hr _ _ hit
    have off (m : r∈L.mask (P.page i)) : False := Finset.disjoint_left.mp clear
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr m))
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
    exact old.private_ i mi r hr (fun eq => off (by simp [Layout.mask,eq]))
      (fun eq => off (by simp [Layout.mask,eq,same])) (confine keep hit (occupied hr))
  · intro r hr live
    apply Finset.mem_insert_of_mem
    apply List.mem_toFinset.mpr
    rcases Finset.mem_insert.mp hr with eq|hit
    · subst r
      obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
      by_contra bad
      exact fresh (Finmap.mem_of_lookup_eq_some (((layout_ i).outside _ _ bad).trans rd))
    exact confine keep (List.mem_toFinset.mp hit) live

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
