module

public import DCH.Hull.ChartBucketRisePatchCascadePublishReplayStep
import Mathlib.Tactic

/-! A reverse pass over the actual loop propagates registration facts down and layout facts up. -/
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

def Walk (c post : Config) (m b : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (A B : Finset ℕ) (x : Leaf) (barrier : Finset ℕ)
    (trash : List ℕ) (n₀ : ℕ) (origin : Tier (n₀+1)) (j : ℕ) (remaining : Finset ℕ) (u : Split.Log.Mem)
    (height : ℕ) (nodeX : Tier (height+1)) (i : ℕ) (above : Finset ℕ) (v : Split.Log.Mem) :=
    ∀{P b' page h requested k},Admissions epoch page post b h requested P b' k →
      Signal page requested c (visible v.heap trash (above∪excluded c m barrier)) fb (v.reg 57) (growth c x epoch.tree.fresh i (height+1) nodeX).events h →
      Signal page requested c (visible u.heap trash (remaining∪excluded c m barrier)) fb (u.reg 57) (growth c x epoch.tree.fresh j (n₀+1) origin).events h ∧
      Pointers c u.heap v.heap ∧
      ∀{labels layout' marks'},March c post P m b b' own frame source epoch fb ids layout_ marks A B u.heap labels layout' marks' remaining
        (protect trash (remaining∪excluded c m barrier)) n₀ (growth c x epoch.tree.fresh j (n₀+1) origin) →
      ∃labels' layouts numbers,March c post P m b b' own frame source epoch fb ids layout_ marks A B v.heap labels' layouts numbers above
        (protect trash (above∪excluded c m barrier)) height (growth c x epoch.tree.fresh i (height+1) nodeX)

theorem Walk.same :
    Walk c post m b own frame source epoch fb ids layout_ marks A B x barrier trash
      n₀ origin j remaining u n₀ origin j remaining u := by
  intro P b' page h requested k add last
  exact ⟨last,fun _ _ _ old => old,fun current => ⟨_,_,_,current⟩⟩

theorem Walk.compose
    (first : Walk c post m b own frame source epoch fb ids layout_ marks A B x barrier trash
      n₀ origin j remaining u height nodeX i above v)
    (next_ : Walk c post m b own frame source epoch fb ids layout_ marks A B x barrier trash
      height nodeX i above v n v₀ idx' R dst) :
    Walk c post m b own frame source epoch fb ids layout_ marks A B x barrier trash
      n₀ origin j remaining u n v₀ idx' R dst := by
  intro P b' page h requested k add last
  obtain ⟨back,pt,up⟩ := next_ add last
  obtain ⟨previous,p,lift⟩ := first add back
  refine ⟨previous,p.follow pt,?_⟩
  intro labels layouts marks current
  obtain ⟨_,_,_,stage_⟩ := lift current
  exact up stage_

theorem old_branch
    (road : Road c m fb own source layout_ x epoch.tree.fresh barrier
      n₀ origin j changed_ remaining stack height finalTree)
    (old : OwnedTree c m own source epoch fb ids layout_ marks height finalTree)
    (clear : Leeway c ids layout_ marks x A height finalTree) :
    OwnedTree c m own source epoch fb ids layout_ marks n₀ origin ∧
      Leeway c ids layout_ marks x A n₀ origin := by
  induction road with
  | root => exact ⟨old,clear⟩
  | up _ _ _ _ _ _ ih =>
    obtain ⟨tree_,free⟩ := ih old clear
    have layer := tree_.layout
    rw [Layer] at layer
    exact ⟨tree_.child (focus_item c x layer.2.2.2 []).1,free.2⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
