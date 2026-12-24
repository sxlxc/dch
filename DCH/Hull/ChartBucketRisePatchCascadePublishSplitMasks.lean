module

public import DCH.Hull.ChartBucketRisePatchCascadePublishBisect
import Mathlib.Tactic

/-! After division each local page hides exactly the old neighboring regions and the opposite sibling. -/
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

theorem split_masks (mi : i∈ids) (mj : j∉ids) :
    let F := twoLayouts layout_ i j L R
    let M := Function.update marks j mr
    let prev := outsideZones P layout_ marks ids i
    let next_ := Insert.insert j ids
    outsideZones P F M next_ i ⊆ prev∪envelope R (P.page j) mr ∧
    outsideZones P F M next_ j ⊆ prev∪envelope L (P.page i) (marks i) := by
  let F := twoLayouts layout_ i j L R
  let M := Function.update marks j mr
  have ne : i≠j := fun eq => mj (eq ▸ mi)
  have old (r) (hit : r∈ids) (off : r≠i) :
      zone P F M r⊆outsideZones P layout_ marks ids i := by
    have diff : r≠j := fun eq => mj (eq ▸ hit)
    simpa only [outsideZones,F,M,twoLayouts,zone,Function.update_of_ne diff,Function.update_of_ne off]
      using (one_zone (c:=P) (layout_:=layout_) (marks:=marks) (Finset.mem_erase.mpr ⟨off,hit⟩))
  constructor
  · intro p hit
    obtain ⟨r,mem,inside⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨off,live⟩ := Finset.mem_erase.mp mem
    rcases Finset.mem_insert.mp live with eq|live
    · subst r
      exact Finset.mem_union_right _ (by simpa only [zone,twoLayouts,Function.update_self] using inside)
    exact Finset.mem_union_left _ (old r live off inside)
  · intro p hit
    obtain ⟨r,mem,inside⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨off,live⟩ := Finset.mem_erase.mp mem
    by_cases eq : r=i
    · subst r
      exact Finset.mem_union_right _ (by simpa only [zone,twoLayouts,Function.update_of_ne ne,
        Function.update_self] using inside)
    exact Finset.mem_union_left _ (old r ((Finset.mem_insert.mp live).resolve_left off) eq inside)

theorem between_masks {E D S B : Finset ℕ}
    (next_ : D⊆E∪S) (within_ : E⊆A) (cut : B⊆A) (image : images P b'⊆A) :
    Preserves (mask h (A∪S)) (mask (mask (mask h B) D) (images P b')) := by
  rw [mask_union,mask_union,←Finset.union_assoc]
  apply mask_subset
  exact Finset.union_subset (Finset.union_subset (cut.trans Finset.subset_union_left)
    (next_.trans (Finset.union_subset_union within_ (Finset.Subset.refl _))))
    (image.trans Finset.subset_union_left)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
