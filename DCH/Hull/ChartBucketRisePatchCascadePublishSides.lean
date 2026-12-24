module

public import DCH.Hull.ChartBucketRisePatchCascadePublishShape
import Mathlib.Tactic

/-! The surviving siblings and the returned child pages fill both sides of the repaired parent. -/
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

def Shapes (post P : Config) (b' : Fleet) (h : Rows 6) (fb : Row) (ids : Finset ℕ)
    (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (n : ℕ) (batch : Sentinels.Symbolic.Batch (n+1)) :=
  ∀t∈batch.result.elems,Shape post P b' h fb ids layout_ marks n t

theorem sides
    (old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent)
    (limit : ∀i,c.active i → i<epoch.tree.fresh)
    (clear : Leeway c ids layout_ marks x A (height+1) parent)
    (peers : Peers c post P m b' own source epoch fb ids layout_ marks A (mask k B) labels' layouts numbers)
    (sub : F⊆B)
    (step : Rewrite P h k labels labels' layout' layouts marks' numbers cut (labels.erase parent.1))
    (larger : labels⊆labels')
    (keep : Preserves (mask h E) (mask k F))
    (pieces : Shapes post P b' (mask h E) fb labels layout' marks' height
      (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent))) :
    let gr := growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)
    ∀s∈(fixPage c x (height+1) parent gr).ret.elems,
      Well (height+1) (Shape post P b' (mask k F) fb labels' layouts numbers height) s.dir := by
  have layer := old.layout
  rw [Layer] at layer
  rw [Leeway] at clear
  obtain ⟨rows,order_⟩ := context c x layer.2.2.2
  obtain ⟨top_,below⟩ := List.nodup_cons.mp (order_.order_.nodup_iff.mp old.clean.unique)
  have fresh_ := limit _ layer.2.2.1.active
  apply order_.repair
  · intro e hit mem
    have ne : e.data.1≠(Carry.child c x (height+1) parent).1 :=
      fun eq => below.disjoint List.mem_cons_self (eq ▸ mem _ List.mem_cons_self)
    obtain ⟨member,view_⟩ := peers (old.child hit) (old.stored_child hit) (clear.1 _ hit ne)
    exact ⟨member,fun _ => view_.more (mask_subset sub _)⟩
  · intro t hit
    refine (pieces _ hit).transfer step larger ?_ keep
    intro i in_ mi
    refine Finset.mem_erase.mpr ⟨?_,mi⟩
    rintro rfl
    have child_ := old.child (focus_item c x layer.2.2.2 []).1
    have rec_ := recorded c x parent.1 child_.clean.cached child_.clean.unique
      (first:=epoch.tree.fresh) (fun i hit => limit _ (child_.links i hit).1)
    rcases (rec_.ready _ hit).2 _ in_ with bad|bad
    · exact top_ (List.mem_append_left _ bad)
    · exact Nat.lt_asymm fresh_ bad.1

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
